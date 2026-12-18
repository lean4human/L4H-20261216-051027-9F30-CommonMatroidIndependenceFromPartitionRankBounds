import Target
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import OAI.Combinatorics.Ryser.Construction.Main
import OAI.Combinatorics.Ryser.Hypergraph.Infinitude

open scoped BigOperators


open Set

/-- `k - 1` copies convert an intersecting family requiring at least `k` vertices
to cover into a counterexample to the prescribed-size matroid statement. -/
theorem CommonMatroidIndependence.not_target_of_intersecting_family {k : ℕ} (hk : 2 ≤ k)
    {E V : Type*} [Fintype E] [Fintype V] (vertex : E → Fin k → V)
    (intersects : ∀ e e', ∃ i, vertex e i = vertex e' i)
    (cover_lower : ∀ C : Finset (Σ _ : Fin k, V),
      (∀ e, ∃ i, Sigma.mk i (vertex e i) ∈ C) → k ≤ C.card) :
    ¬ wishpool_target_prop := by
  classical
  intro target
  let Copies := Fin (k - 1) × E
  let n := Fintype.card Copies
  let ground : Fin n ≃ Copies := (Fintype.equivFin Copies).symm
  let Pairs := Fin (k - 1) × V
  let label (i : Fin k) (x : Fin n) : Pairs :=
    ((ground x).1, vertex (ground x).2 i)
  let M (i : Fin k) : Matroid (Fin n) := (Matroid.freeOn (univ : Set Pairs)).comap (label i)
  have full (i : Fin k) : (M i).E = univ := by simp [M]
  have rank (partition : Fin n → Fin k) : k * (k - 1) ≤
      ∑ i : Fin k, ((M i).eRk {x | partition x = i}).toNat := by
    let C (i : Fin k) := (Finset.univ.filter fun x => partition x = i).image (label i)
    let fiber (c : Fin (k - 1)) (i : Fin k) :=
      ((C i).filter fun p => p.1 = c).image Prod.snd
    let cover (c : Fin (k - 1)) : Finset (Σ _ : Fin k, V) := Finset.univ.sigma (fiber c)
    have hCover (c : Fin (k - 1)) : k ≤ (cover c).card := by
      apply cover_lower
      intro e
      let x := ground.symm (c,e)
      let i := partition x
      have hx : ground x = (c,e) := ground.apply_symm_apply _
      have hlabel : label i x = (c,vertex e i) := by simp [label,hx]
      refine ⟨i, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      apply Finset.mem_image.mpr
      refine ⟨label i x,Finset.mem_filter.mpr ⟨?_,?_⟩,?_⟩
      · exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩
      · rw [hlabel]
      · rw [hlabel]
    have hFiber (i : Fin k) : ∑ c : Fin (k - 1), (fiber c i).card = (C i).card := by
      calc
        ∑ c : Fin (k - 1), (fiber c i).card =
            ∑ c : Fin (k - 1), ((C i).filter fun p => p.1 = c).card := by
          apply Finset.sum_congr rfl
          intro c _
          apply Finset.card_image_of_injOn
          intro a ha b hb he
          exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) he
        _ = (C i).card := (Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
    have hRank (i : Fin k) : ((M i).eRk {x | partition x = i}).toNat = (C i).card := by
      have hImage : label i '' {x | partition x = i} = (C i : Set Pairs) := by
        ext v
        simp [C]
      change (((Matroid.freeOn (univ : Set Pairs)).comap (label i)).eRk _).toNat = _
      rw [Matroid.eRk_comap,hImage]
      have hI : (Matroid.freeOn (univ : Set Pairs)).Indep (C i : Set Pairs) :=
        Matroid.freeOn_indep_iff.mpr (subset_univ _)
      rw [hI.eRk_eq_encard]
      simp
    calc
      k * (k - 1) = ∑ _c : Fin (k - 1), k := by simp [Nat.mul_comm]
      _ ≤ ∑ c : Fin (k - 1), (cover c).card := Finset.sum_le_sum (fun c _ => hCover c)
      _ = ∑ c : Fin (k - 1), ∑ i : Fin k, (fiber c i).card := by simp [cover, Finset.card_sigma]
      _ = ∑ i : Fin k, ∑ c : Fin (k - 1), (fiber c i).card := Finset.sum_comm
      _ = ∑ i : Fin k, ((M i).eRk {x | partition x = i}).toNat := by simp_rw [hFiber, hRank]
  obtain ⟨X,hX,hIndep⟩ := target n k k hk M full rank
  have hCopy : InjOn (fun x => (ground x).1) X := by
    intro x hx y hy hxy
    obtain ⟨i,hi⟩ := intersects (ground x).2 (ground y).2
    have hLabel : label i x = label i y := Prod.ext hxy hi
    exact (Matroid.comap_indep_iff.mp (hIndep i)).2 hx hy hLabel
  have hle := ncard_le_ncard_of_injOn (fun x => (ground x).1)
    (t := univ) (fun _ _ => mem_univ _) hCopy
  simp [hX] at hle
  omega

/-- The same construction applies when an edge is given as a set of vertices
with a unique vertex in each part. The parts may have different sizes. -/
theorem CommonMatroidIndependence.not_target_of_partite_uniform {k : ℕ} (hk : 2 ≤ k)
    {V : Type*} [Fintype V] [DecidableEq V] (H : Finset (Finset V))
    (part : V → Fin k)
    (partite : ∀ e ∈ H, ∀ i, ∃! v, v ∈ e ∧ part v = i)
    (intersects : ∀ e ∈ H, ∀ e' ∈ H, e ≠ e' → (e ∩ e').Nonempty)
    (cover_lower : ∀ C : Finset V,
      (∀ e ∈ H, ∃ v ∈ C, v ∈ e) → k ≤ C.card) : ¬ wishpool_target_prop := by
  classical
  let vertex (e : ↥H) (i : Fin k) := (partite e.1 e.2 i).exists.choose
  have specification (e : ↥H) (i : Fin k) : vertex e i ∈ e.1 ∧ part (vertex e i) = i :=
    (partite e.1 e.2 i).exists.choose_spec
  have identify (e : ↥H) {v : V} (hv : v ∈ e.1) : vertex e (part v) = v := by
    obtain ⟨w, _, unique⟩ := partite e.1 e.2 (part v)
    exact (unique (vertex e (part v)) (specification e (part v))).trans
      (unique v ⟨hv,rfl⟩).symm
  apply CommonMatroidIndependence.not_target_of_intersecting_family hk vertex
  · intro e e'
    by_cases h : e.1 = e'.1
    · cases Subtype.ext h
      exact ⟨⟨0,by omega⟩,rfl⟩
    obtain ⟨v,hv⟩ := intersects e.1 e.2 e'.1 e'.2 h
    obtain ⟨he, he'⟩ := Finset.mem_inter.mp hv
    exact ⟨part v,(identify e he).trans (identify e' he').symm⟩
  · intro C hC
    let vertices := C.image (fun v => v.2)
    refine (cover_lower vertices ?_).trans Finset.card_image_le
    intro e he
    obtain ⟨i,hi⟩ := hC ⟨e,he⟩
    exact ⟨vertex ⟨e,he⟩ i, Finset.mem_image.mpr ⟨⟨i,vertex ⟨e,he⟩ i⟩,hi,rfl⟩,
      (specification ⟨e,he⟩ i).1⟩

open OAI.RyserCoveringCounterexample

/-- Convert the source library's counterexample predicate into the exact portal negation. -/
theorem CommonMatroidIndependence.not_target_of_counterexample_rank {r : ℕ} (hr : 2 ≤ r)
    (counterexample : CounterexampleRank r) : ¬ wishpool_target_prop := by
  obtain ⟨V, fin, dec, H, _, _, ⟨part, partite⟩, intersects, _, _, covering⟩ := counterexample
  letI : Fintype V := fin
  letI : DecidableEq V := dec
  refine CommonMatroidIndependence.not_target_of_partite_uniform hr H part partite intersects ?_
  intro C hits
  rw [← covering]
  exact IsCover.coverNumber_le (H := H) hits

/- The hypergraph theorem is from OpenAI, A counterexample to Ryser's
covering conjecture (September 23, 2026), Apache-2.0, source revision
d8a83e95f2784780115951f4e26343f0de305676. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  obtain ⟨r, hr, hlarge⟩ := OAI.RyserCoveringCounterexample.infinite_counterexampleRanks.exists_gt 1
  exact CommonMatroidIndependence.not_target_of_counterexample_rank (by omega) hr
