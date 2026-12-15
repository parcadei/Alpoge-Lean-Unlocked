import P.ExistsBaseCoordinatesOfGaloisStableLin_M57966

set_option autoImplicit false
noncomputable section
namespace ValuedSubmodule_1.GeneratedSubfields
open Submodule Set Module
open UniformBounds_1.ThetaLevelHypotheses
theorem stop {k Ω R τ : Type} [Field k] [Field Ω] [Field R] [Algebra Ω R] [Algebra k R] {p : ℕ} {C : R →+ R} {Y : R} (h1 : ∀ a b, C (a ^ p * b) = a * C b) [Fact p.Prime] [CharP R p]
    (δ : τ → Derivation k R R) (h4 : ∀ g, ∀ F : Submodule Ω R, (∀ c : Ω, C (c • g) ∈ F) → g ∈ TupleClosureAxioms p C Y F)
    (h5 : ∀ S ≥ MonotoneOrbitBounds Ω C, (∀ a, ∀ g ∈ S, δ a g ∈ S) → ∀ g ∈ S, C g ^ p * Y ∈ S) (abv_100 : ∀ a, ∀ g ∈ MonotoneOrbitBounds Ω C, δ a g ∈ MonotoneOrbitBounds Ω C)
    {F V : Submodule Ω R} {K : ℕ → Submodule Ω R} {ρ J : ℕ} (f : V.FG) (r : finrank Ω V < ρ) (h_loc_3649 : ρ ≤ J)
    (ch : ∀ i < ρ, ∀ v ∈ F, ∀ η ∈ K i, v * η ∈ K (i + 1) ∧ ∀ a, δ a v * η ∈ K (i + 1) ∧ v * δ a η ∈ K (i + 1)) (cl : ∀ i ≤ ρ, ∀ g ∈ F ^ (J - i) * K i, C g ∈ V) :
    ∃ n ≤ ρ, TupleClosureAxioms p C Y (associated_submodule h1 (F ^ (J - n) * K n)) ≤ F ^ (J - n) * K n ⊔ MonotoneOrbitBounds Ω C := by
  obtain ⟨definable_iterate_growth_bounds, double_variable_polynomial⟩ := fin (p := p) (C := C) (Y := Y) f
  have lt : ∀ {U U' : Submodule Ω R}, MonotoneOrbitBounds Ω C ≤ U → U < U' → U' ≤ TupleClosureAxioms p C Y V → mollify_support_and_fderiv C U < mollify_support_and_fderiv C U' := fun n l q => quotient_dimension_strict_mono (definable_iterate_growth_bounds.of_le (map_mono q)) n l
  have norm_sq_mul_pow_le_sum_of_squares : ∀ j ≤ ρ, F ^ (J - j) * K j ⊔ MonotoneOrbitBounds Ω C ≤ TupleClosureAxioms p C Y V := fun j l => sup_le (fun g m => h4 g _ fun c => cl j l _ (smul_mem _ c m)) le_sup_right
  have period_pairing_sequence : ∀ j < ρ, J - j = J - (j + 1) + 1 := fun j l => by omega
  have local_congruence_of_intertwining : ∀ j < ρ, F ^ (J - j) * K j ⊔ MonotoneOrbitBounds Ω C ≤ F ^ (J - (j + 1)) * K (j + 1) ⊔ MonotoneOrbitBounds Ω C := fun j l => sup_le_sup_right (by
    rw [period_pairing_sequence j l, pow_succ, mul_assoc]
    exact mul_le_mul' le_rfl (mul_le.2 fun v m η q => (ch j l v m η q).1)) _
  obtain ⟨n, evr_100, par_102⟩ : ∃ n, n < ρ ∧ F ^ (J - n) * K n ⊔ MonotoneOrbitBounds Ω C = F ^ (J - (n + 1)) * K (n + 1) ⊔ MonotoneOrbitBounds Ω C := by
    by_contra! H
    have : ∀ n ≤ ρ, n ≤ mollify_support_and_fderiv C (F ^ (J - n) * K n ⊔ MonotoneOrbitBounds Ω C) := fun n => by
      induction n with
      | zero => exact fun _ => Nat.zero_le _
      | succ n ih => exact fun l => (ih (by omega)).trans_lt (lt le_sup_right ((local_congruence_of_intertwining _ l).lt_of_ne (H n l)) (norm_sq_mul_pow_le_sum_of_squares _ l))
    have c := this ρ le_rfl
    rcases (norm_sq_mul_pow_le_sum_of_squares ρ le_rfl).eq_or_lt with e | l
    · rw [e] at c; omega
    · have := lt le_sup_right l le_rfl
      omega
  refine ⟨n, evr_100.le, sup_le (span_le.2 ?_) le_sup_right⟩
  rintro _ ⟨_, ⟨g, m, rfl⟩, rfl⟩
  refine h5 _ le_sup_right (fun a g m => ?_) g (mem_sup_left m)
  obtain ⟨g, u, z, v, rfl⟩ := mem_sup.1 m
  rw [map_add, par_102]
  refine add_mem (mem_sup_left ?_) (mem_sup_right (abv_100 a z v))
  rw [period_pairing_sequence _ evr_100] at u
  refine Submodule.mul_induction_on (C := fun g => δ a g ∈ F ^ (J - (n + 1)) * K (n + 1)) u (fun x c η q => ?_) fun _ _ p q => map_add (δ a) _ _ ▸ add_mem p q
  rw [(δ a).leibniz, smul_eq_mul, smul_eq_mul, mul_comm η]
  refine add_mem ?_ ?_
  · have : F * span Ω {δ a η} ≤ K (n + 1) := mul_le.2 fun v m z l => by
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 l
      exact mul_smul_comm c v _ ▸ smul_mem _ c ((ch _ evr_100 v m η q).2 a).2
    refine mul_le_mul' le_rfl this ?_
    rw [← mul_assoc, ← pow_succ]
    exact mul_mem_mul c (subset_span rfl)
  · have : span Ω (δ a '' F) * span Ω {η} ≤ K (n + 1) := by
      rw [span_mul_span]
      refine span_le.2 ?_
      rintro _ ⟨_, ⟨v, m, rfl⟩, _, rfl, rfl⟩
      exact ((ch _ evr_100 v m _ q).2 a).1
    refine mul_le_mul' le_rfl this ?_
    rw [← mul_assoc]
    exact mul_mem_mul (derivation_mul_pow_succ _ F _ x c) (subset_span rfl)
end ValuedSubmodule_1.GeneratedSubfields
