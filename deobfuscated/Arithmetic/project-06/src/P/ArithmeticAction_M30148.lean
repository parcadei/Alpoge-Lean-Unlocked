module
public import P.DistLeOfRareResidueError_M61427
public import P.CombinedArithmeticConditions_M53852
public import P.ModularConditionsOfValuation_M39825

@[expose] public section

open Corollaries_1 UpperHalfPlane Matrix Real Filter Topology Polynomial
open scoped MatrixGroups Classical

namespace PrimeValuations.A
noncomputable section
variable {O : ValuationSubring ℂ} {N : ℕ}

theorem root_monic_mem {q : ℂ[X]} (m : q.Monic) (h : ∀ i, q.coeff i ∈ O) {z : ℂ} (e : q.eval z = 0) : z ∈ O := by
  obtain ⟨r, r1, -, add_le_mul_add_div⟩ := lifts_and_degree_eq_and_monic
    ((lifts_iff_coeff_lifts (f := algebraMap O ℂ) q).2 fun i => ⟨⟨_, h i⟩, rfl⟩) m
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (⟨r, add_le_mul_add_div, by rwa [← eval_map, r1]⟩ : IsIntegral O z)
  exact y.2
theorem mem_of_pow_mem_2 {z : ℂ} {n : ℕ} (hn : n ≠ 0) (h : z ^ n ∈ O) : z ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rwa [map_pow, pow_le_one_iff hn] at h

theorem generator_u_ne_zero (P : DifferentialGeneratingSystem) : P.u ≠ 0 := fun h => upper_half_plane_value_ne_zero_1 P.τ (by rw [← P.scaled_ball_mean_le_integral, h]; simp)
theorem combine_residue_coordinates_with_add_hom (P : DifferentialGeneratingSystem) : modular_discriminant P.τ = P.c₄ ^ 3 := by
  rw [← combined_arithmetic_conditions.2.2.2.1, modular_value_1, ← P.scaled_ball_mean_le_integral, DifferentialGeneratingSystem.c₄]; ring
theorem discriminant_sub_eq_square (P : DifferentialGeneratingSystem) : modular_discriminant P.τ - 1728 = P.c₆ ^ 2 := by
  have h := P.scaled_ball_mean_le_integral
  have := generator_u_ne_zero P
  rw [upper_half_plane_value] at h
  rw [combine_residue_coordinates_with_add_hom, DifferentialGeneratingSystem.c₄, DifferentialGeneratingSystem.c₆]
  field_simp
  linear_combination (-1728) * h
theorem exists_differential_system (τ : ℍ) : ∃ P : DifferentialGeneratingSystem, P.τ = τ :=
  let ⟨u, h⟩ := IsAlgClosed.exists_pow_nat_eq (upper_half_plane_value τ) (by norm_num : 0 < 6); ⟨⟨τ, u, h⟩, rfl⟩
def arithmeticAction_1 (g : SL(2, ℤ)) (P : DifferentialGeneratingSystem) : DifferentialGeneratingSystem := ⟨g • P.τ, IterateUpperBound.automorphy_factor g P.τ ^ 2 * P.u, by
  rw [(IterateUpperBound.upper_half_plane_transformation g P.τ).2.2, ← P.scaled_ball_mean_le_integral]; ring⟩
theorem automorphy_factor_ne_zero_1 (g : SL(2, ℤ)) (P : DifferentialGeneratingSystem) : IterateUpperBound.automorphy_factor g P.τ ≠ 0 := fun h => generator_u_ne_zero (arithmeticAction_1 g P) (by simp [arithmeticAction_1, h])
theorem arithmetic_action_preserves_c_four (g : SL(2, ℤ)) (P : DifferentialGeneratingSystem) : (arithmeticAction_1 g P).c₄ = P.c₄ := by
  have := automorphy_factor_ne_zero_1 g P
  simp only [arithmeticAction_1, DifferentialGeneratingSystem.c₄, (IterateUpperBound.upper_half_plane_transformation g P.τ).1]; field_simp
theorem arithmetic_action_preserves_c_six (g : SL(2, ℤ)) (P : DifferentialGeneratingSystem) : (arithmeticAction_1 g P).c₆ = P.c₆ := by
  have := automorphy_factor_ne_zero_1 g P
  simp only [arithmeticAction_1, DifferentialGeneratingSystem.c₆, (IterateUpperBound.upper_half_plane_transformation g P.τ).2.1]; field_simp
def modular_vector_action (g : SL(2, ℤ)) (a : Fin 2 → ZMod N) : Fin 2 → ZMod N := dist_le_of_rare_residue_error N (g⁻¹).1 *ᵥ a
theorem reduce_prime_pow_mul (X Y : matrix_degree_condition_1) : dist_le_of_rare_residue_error N (X * Y) = dist_le_of_rare_residue_error N X * dist_le_of_rare_residue_error N Y := Matrix.map_mul (f := Int.castRingHom (ZMod N))
theorem modular_vector_action_one (a : Fin 2 → ZMod N) : modular_vector_action 1 a = a := by simp [modular_vector_action, dist_le_of_rare_residue_error]
theorem modular_vector_action_mul (g h : SL(2, ℤ)) (a : Fin 2 → ZMod N) : modular_vector_action (g * h) a = modular_vector_action h (modular_vector_action g a) := by
  rw [modular_vector_action, _root_.mul_inv_rev]
  exact (congrArg (· *ᵥ a) (reduce_prime_pow_mul (h⁻¹).1 (g⁻¹).1)).trans (mulVec_mulVec ..).symm
theorem modular_vector_action_injective (g : SL(2, ℤ)) : Function.Injective (modular_vector_action (N := N) g) := fun a b e => by
  simpa only [← modular_vector_action_mul, mul_inv_cancel, modular_vector_action_one] using congrArg (modular_vector_action g⁻¹) e
theorem modular_vector_action_ne_zero (g : SL(2, ℤ)) {a : Fin 2 → ZMod N} (h : a ≠ 0) : modular_vector_action g a ≠ 0 :=
  fun e => h (modular_vector_action_injective g (e.trans (mulVec_zero _).symm))
theorem arithmetic_action_torsion_coordinate [Fact (1 < N)] (g : SL(2, ℤ)) (P : DifferentialGeneratingSystem) (a : Fin 2 → ZMod N) : (arithmeticAction_1 g P).x N a = P.x N (modular_vector_action g a) := by
  have := automorphy_factor_ne_zero_1 g P
  have e := IterateUpperBound.modular_torsion_value_smul N g (modular_vector_action g a) P.τ
  rw [show g.1.map ((↑) : ℤ → ZMod N) *ᵥ modular_vector_action g a = modular_vector_action g⁻¹ (modular_vector_action g a) by rw [modular_vector_action.eq_1 g⁻¹, inv_inv], ← modular_vector_action_mul,
    mul_inv_cancel, modular_vector_action_one] at e
  simp only [arithmeticAction_1, DifferentialGeneratingSystem.x, e]; field_simp

variable (O N) in
def GradedPowerSeriesAction [Fact (1 < N)] : Subring (DifferentialGeneratingSystem → ℂ) where
  carrier := {F | ∃ (f : ℍ → ℂ) (A : ℕ) (φ : PowerSeries O), has_modular_expansion N A f (φ.map O.subtype) ∧ ∀ P, F P = f P.τ}
  mul_mem' := fun ⟨f, A, φ, a, b⟩ ⟨g, B, ψ, c, d⟩ => ⟨fun τ => f τ * g τ, A + B, φ * ψ, by
    rw [map_mul]; exact a.mul (zero_lt_one.trans Fact.out) c, fun P => by rw [Pi.mul_apply, b, d]⟩
  add_mem' := fun ⟨f, A, φ, a, b⟩ ⟨g, B, ψ, c, d⟩ => ⟨fun τ => f τ + g τ, A + B, .X ^ B * φ + .X ^ A * ψ, by
    simp only [map_add, map_mul, map_pow, PowerSeries.map_X]
    exact (a.has_modular_expansion_shift B).add (add_comm B A ▸ c.has_modular_expansion_shift A), fun P => by rw [Pi.add_apply, b, d]⟩
  neg_mem' := fun ⟨f, A, φ, a, b⟩ => ⟨fun τ => -1 * f τ, A, -φ, by simpa using a.expansion_const_mul (-1), fun P => by simp [b]⟩
  zero_mem' := ⟨0, 0, 0, fun τ => by simp, fun _ => rfl⟩
  one_mem' := ⟨1, 0, 1, fun τ => by
    simpa [PowerSeries.coeff_one] using hasSum_single (f := fun n : ℕ =>
      if n = 0 then Function.Periodic.qParam N τ ^ n else 0) 0 fun n h => if_neg h, fun _ => rfl⟩
variable [Fact (1 < N)]
theorem mem_graded_action_of_coefficients {f : ℍ → ℂ} {A : ℕ} {φ : PowerSeries ℂ} (h : has_modular_expansion N A f φ) (c : ∀ n, φ.coeff n ∈ O) :
    (fun P : DifferentialGeneratingSystem => f P.τ) ∈ GradedPowerSeriesAction O N :=
  ⟨f, A, .mk fun n => ⟨_, c n⟩, by convert h; ext n; simp, fun _ => rfl⟩
theorem fourier_series_mem_graded_action {f : ℍ → ℂ} {A : ℕ} {β : ℕ → ℂ} (h : has_fourier_expansion_2 N A f β) (c : ∀ n, β n ∈ O) :
    (fun P : DifferentialGeneratingSystem => f P.τ) ∈ GradedPowerSeriesAction O N := mem_graded_action_of_coefficients (φ := .mk β) (fun τ => by simpa using h.2 τ) (by simpa using c)
theorem constant_mem_graded_action {c : ℂ} (h : c ∈ O) : (fun _ : DifferentialGeneratingSystem => c) ∈ GradedPowerSeriesAction O N := by
  obtain ⟨f, A, φ, a, b⟩ := (GradedPowerSeriesAction O N).one_mem
  exact ⟨fun τ => c * f τ, A, .C ⟨c, h⟩ * φ, by simpa using a.expansion_const_mul c, fun P => by simp [← b]⟩
theorem invariant_eq_polynomial_discriminant {F : DifferentialGeneratingSystem → ℂ} (h : F ∈ GradedPowerSeriesAction O N) (inv : ∀ g P, F (arithmeticAction_1 g P) = F P) :
    ∃ H : O[X], ∀ P, F P = aeval (modular_discriminant P.τ) H := by
  obtain ⟨f, A, φ, a, b⟩ := h
  obtain ⟨H, -, -, e⟩ := dedekind_field_condition_holds O ⊤ N A (fun n => φ.coeff n) f (zero_lt_one.trans Fact.out)
    (fun g τ => by obtain ⟨P, rfl⟩ := exists_differential_system τ; rw [← b, ← inv g, b]; rfl) (fun _ => trivial) fun τ => by simpa using a τ
  exact ⟨H, fun P => (b P).trans (e _)⟩
def coordinate_weight (P : DifferentialGeneratingSystem) : ℂ := (2 * π) ^ 2 / P.u
variable (O N) in
def Hom (k : ℕ) (F : DifferentialGeneratingSystem → ℂ) : Prop := ∃ φ ∈ GradedPowerSeriesAction O N, F = φ * coordinate_weight ^ k
theorem Hom.mul {k l : ℕ} {F G : DifferentialGeneratingSystem → ℂ} (a : Hom O N k F) (b : Hom O N l G) : Hom O N (k + l) (F * G) := by
  obtain ⟨φ, a, rfl⟩ := a
  obtain ⟨ψ, b, rfl⟩ := b
  exact ⟨_, mul_mem a b, by ring⟩
theorem Hom.pow {k : ℕ} {F : DifferentialGeneratingSystem → ℂ} (a : Hom O N k F) (n : ℕ) : Hom O N (k * n) (F ^ n) := by
  obtain ⟨φ, a, rfl⟩ := a
  exact ⟨_, pow_mem a n, by ring⟩
theorem Hom.pol_100 {ι : Type} {k : ℕ} {s : Finset ι} {F : ι → DifferentialGeneratingSystem → ℂ} (h : ∀ i ∈ s, Hom O N k (F i)) :
    Hom O N k (∑ i ∈ s, F i) := by
  choose! φ a b using h
  exact ⟨_, sum_mem a, by rw [Finset.sum_mul]; exact Finset.sum_congr rfl b⟩
theorem Hom.coeff {ι : Type} {k : ℕ} {s : Finset ι} {F : ι → DifferentialGeneratingSystem → ℂ} (h : ∀ i ∈ s, Hom O N k (F i)) (n : ℕ) :
    Hom O N (k * (s.card - n)) ((∏ i ∈ s, (X + C (F i))).coeff n) := by
  by_cases l : n ≤ s.card
  · rw [Finset.prod_X_add_C_coeff _ _ l]
    refine Hom.pol_100 fun t ht => ?_
    obtain ⟨t1, t2⟩ := Finset.mem_powersetCard.1 ht
    choose! φ a b using h
    refine ⟨_, prod_mem fun i hi => a i (t1 hi), ?_⟩
    rw [Finset.prod_congr rfl fun i hi => b i (t1 hi), Finset.prod_mul_distrib, Finset.prod_const, t2, pow_mul]
  · refine ⟨0, zero_mem _, (coeff_eq_zero_of_natDegree_lt ((natDegree_prod_le _ _).trans_lt ?_)).trans (by simp)⟩
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans_lt (by simpa using l)
    compute_degree
theorem Hom.exists_etale_chart_auxiliary {k : ℕ} {F : DifferentialGeneratingSystem → ℂ} (a : Hom O N (6 * k) F) : F ∈ GradedPowerSeriesAction O N := by
  obtain ⟨φ, a, rfl⟩ := a
  obtain ⟨d, -, h⟩ := inverse_discriminant_expansion N (zero_lt_one.trans Fact.out)
  rw [pow_mul]
  refine mul_mem a (pow_mem ?_ k)
  convert mem_graded_action_of_coefficients (O := O) h (by simp) using 1
  funext P
  have : (π : ℂ) ≠ 0 := by simp
  rw [Pi.pow_apply, coordinate_weight, div_pow, P.scaled_ball_mean_le_integral, upper_half_plane_value_eq_discriminant]; field_simp
theorem hom_c_four : Hom O N 2 DifferentialGeneratingSystem.c₄ := by
  obtain ⟨d, h⟩ := eisenstein_four_integral_modular_expansion N (zero_lt_one.trans Fact.out)
  exact ⟨_, mem_graded_action_of_coefficients h (by simp), funext fun P => by simp only [DifferentialGeneratingSystem.c₄, upper_half_plane_function_eq_scaled_eisenstein, Pi.mul_apply, Pi.pow_apply, coordinate_weight]; ring⟩
theorem hom_c_six : Hom O N 3 DifferentialGeneratingSystem.c₆ := by
  obtain ⟨d, h⟩ := eisenstein_six_integral_modular_expansion N (zero_lt_one.trans Fact.out)
  exact ⟨_, mem_graded_action_of_coefficients h (by simp), funext fun P => by simp only [DifferentialGeneratingSystem.c₆, eisenstein_six_normalization, Pi.mul_apply, Pi.pow_apply, coordinate_weight]; ring⟩
end
end PrimeValuations.A
