-- Adapted from OpenAI Math by Codex for Lean4Human on 2026-12-18.
-- The upstream source is licensed under Apache-2.0. See the submission commit.
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

namespace OAI

section

namespace RyserCoveringCounterexample.Incidence.FiniteSetEstimates

open Finset Nat
open scoped Pointwise

variable {G : Type*} [DecidableEq G]

section Group
variable [Group G] {A B C : Finset G}

@[to_additive                                                             ]
theorem ruzsa_triangle_inequality_div_div_div (A B C : Finset G) :
    (Finset.card (A / C)) * (Finset.card B) ≤ (Finset.card (A / B)) * (Finset.card (C / B)) := by
  exact Finset.ruzsa_triangle_inequality_div_div_div A B C

@[to_additive                                                             ]
theorem ruzsa_triangle_inequality_div_mul_mul (A B C : Finset G) :
    (Finset.card (A / C)) * (Finset.card B) ≤ (Finset.card (A * B)) * (Finset.card (C * B)) := by
  exact Finset.ruzsa_triangle_inequality_div_mul_mul A B C

@[to_additive]
theorem pluennecke_petridis_inequality_mul (C : Finset G)
    (hA : ∀ A' ⊆ A, (Finset.card (A * B)) * (Finset.card A') ≤ (Finset.card (A' * B)) * (Finset.card A)) :
    (Finset.card (C * A * B)) * (Finset.card A) ≤ (Finset.card (A * B)) * (Finset.card (C * A)) := by
  exact Finset.pluennecke_petridis_inequality_mul C hA

end Group

variable [CommGroup G] {A B C : Finset G}

@[to_additive
                                                                                        ]
theorem pluennecke_ruzsa_inequality_pow_div_pow_mul (hA : A.Nonempty) (B : Finset G) (m n : ℕ) :
    (Finset.card (B ^ m / B ^ n)) ≤ ((Finset.card (A * B)) / (Finset.card A) : ℚ≥0) ^ (m + n) * (Finset.card A) := by
  exact Finset.pluennecke_ruzsa_inequality_pow_div_pow_mul hA B m n

@[to_additive                                                                ]
theorem pluennecke_ruzsa_inequality_pow_div_pow_div (hA : A.Nonempty) (B : Finset G) (m n : ℕ) :
    (Finset.card (B ^ m / B ^ n)) ≤ ((Finset.card (A / B)) / (Finset.card A) : ℚ≥0) ^ (m + n) * (Finset.card A) := by
  exact Finset.pluennecke_ruzsa_inequality_pow_div_pow_div hA B m n

end RyserCoveringCounterexample.Incidence.FiniteSetEstimates

end

end OAI
