import Mathlib
import P.SquareCornerBounds_M61624

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition
open Matrix
open L (SurjectiveParabolicLieEndomorphism)

section gen
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] {v : Val K}

theorem eq_of_mul_vec_eq {A B : transform_compatible n K} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun y => by simpa [Matrix.toLin'_apply] using h y)

theorem separating_coordinates_mono_1 {ι κ : Type} {r s : ℝ} {A : Matrix ι κ K} (h : SeparatingLevelCoordinates v r A) (e : r ≤ s) : SeparatingLevelCoordinates v s A :=
  fun i j => (h i j).trans e
theorem arithmetic_function_family_mono_1 {ι : Type} {r s : ℝ} {x : ι → K} (h : Ari_100 v r x) (e : r ≤ s) : Ari_100 v s x := fun i => (h i).trans e
theorem arithmetic_function_sub {ι : Type} {r : ℝ} {x y : ι → K} (a : Ari_100 v r x) (b : Ari_100 v r y) : Ari_100 v r (x - y) := by
  rw [sub_eq_add_neg]; exact Ari_100.add a fun i => by simpa using b i
theorem arithmetic_family_zero {ι : Type} {r : ℝ} (h : 0 ≤ r) : Ari_100 v r (0 : ι → K) := fun i => by simpa using h

theorem mem_weight_iff_ad_mul_vec {h y : complex_coordinate_condition n K} {i : ℤ} : y ∈ wt L h i ↔ ad L K h *ᵥ y = (i : K) • y := by
  simp [wt, Module.End.mem_eigenspace_iff]

theorem weight_mem_lower_filtration {h y : complex_coordinate_condition n K} {i j : ℤ} (hj : j ≤ i) (hy : y ∈ wt L h j) : y ∈ lo L h i :=
  (le_iSup₂ (f := fun j (_ : j ≤ i) => wt L h j) j hj) hy

theorem mul_vec_mem_weight_space_1 {h : complex_coordinate_condition n K} {M : transform_compatible n K} (hM : M * ad L K h = ad L K h * M) {j : ℤ} {y : complex_coordinate_condition n K}
    (hy : y ∈ wt L h j) : M *ᵥ y ∈ wt L h j := by
  rw [mem_weight_iff_ad_mul_vec] at *
  rw [mulVec_mulVec, ← hM, ← mulVec_mulVec, hy, mulVec_smul]

theorem mul_vec_mem_low {h : complex_coordinate_condition n K} {M : transform_compatible n K} (hM : M * ad L K h = ad L K h * M) (i : ℤ) {y : complex_coordinate_condition n K}
    (hy : y ∈ lo L h i) : M *ᵥ y ∈ lo L h i := by
  have : lo L h i ≤ (lo L h i).comap M.mulVecLin := iSup₂_le fun j hj z hz => by
    simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
    exact weight_mem_lower_filtration hj (mul_vec_mem_weight_space_1 hM hz)
  exact this hy

theorem matrix_ext_of_weight_spaces_1 {c : ℕ} {h : complex_coordinate_condition n K} (hz : IntegralMatrixRealization L c h) {A B : transform_compatible n K}
    (e : ∀ i ∈ Set.Icc (-c : ℤ) c, ∀ y ∈ wt L h i, A *ᵥ y = B *ᵥ y) : A = B := by
  apply eq_of_mul_vec_eq
  intro y
  have hle : (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L h i) ≤ LinearMap.ker (A - B).mulVecLin :=
    iSup₂_le fun i hi z hz => by simp [sub_mulVec, e i hi z hz]
  have : y ∈ LinearMap.ker (A - B).mulVecLin := hle (by unfold IntegralMatrixRealization at hz; rw [hz]; exact Submodule.mem_top)
  simpa [sub_mulVec, sub_eq_zero] using this

theorem integral_matrix_realization_mono {c c' : ℕ} {h : complex_coordinate_condition n K} (hz : IntegralMatrixRealization L c h) (hc : c ≤ c') : IntegralMatrixRealization L c' h := by
  unfold IntegralMatrixRealization at *
  exact top_unique (hz.symm.le.trans (biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩))

theorem ad_mul_vec_eq_mul_ad {z : transform_compatible n K} (hz : z ∈ exists_common_valuation_denominator L K) (a : complex_coordinate_condition n K) : ad L K (z *ᵥ a) = z * ad L K a := eq_of_mul_vec_eq fun y => by
  have hz' : ∀ x, z * ad L K x = ad L K x * z := hz
  rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap, mulVec_mulVec, ← hz' y, ← mulVec_mulVec, finite_scale_index.L.ad_mul_vec_eq_neg_swap y a, mulVec_neg, neg_neg, mulVec_mulVec]

theorem commutes_with_element_and_inverse {g : GL (Fin n) K} (h : g ∈ G L K) : (SurjectiveParabolicLieEndomorphism L g.1 ∧ SurjectiveParabolicLieEndomorphism L g⁻¹.1) ∧
    (∀ z ∈ exists_common_valuation_denominator L K, z * g.1 = g.1 * z) ∧ (∀ z ∈ exists_common_valuation_denominator L K, z * g⁻¹.1 = g⁻¹.1 * z) := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 h
  have a := (Submonoid.mem_units_iff _ _).1 h1
  have b := (Submonoid.mem_units_iff _ _).1 h2
  exact ⟨a, fun z hz => Submonoid.mem_centralizer_iff.1 b.1 z hz, fun z hz => Submonoid.mem_centralizer_iff.1 b.2 z hz⟩

theorem commute_and_inv_commute {S : Set (transform_compatible n K)} {g : GL (Fin n) K} (h : g ∈ smooth_mollifier_commutator_deriv_bound S) :
    (∀ z ∈ S, z * g.1 = g.1 * z) ∧ (∀ z ∈ S, z * g⁻¹.1 = g⁻¹.1 * z) := by
  have b := (Submonoid.mem_units_iff _ _).1 h
  exact ⟨fun z hz => Submonoid.mem_centralizer_iff.1 b.1 z hz, fun z hz => Submonoid.mem_centralizer_iff.1 b.2 z hz⟩

theorem mollifier_bound_antitone {S T : Set (transform_compatible n K)} (hST : S ⊆ T) {g : GL (Fin n) K} (h : g ∈ smooth_mollifier_commutator_deriv_bound T) : g ∈ smooth_mollifier_commutator_deriv_bound S := by
  have b := (Submonoid.mem_units_iff _ _).1 h
  exact (Submonoid.mem_units_iff _ _).2 ⟨Submonoid.centralizer_le hST b.1, Submonoid.centralizer_le hST b.2⟩

theorem stabilizer_and_inv_fix {x : complex_coordinate_condition n K} {g : GL (Fin n) K} (h : g ∈ projection_sum_smul_eq_self x) : g.1 *ᵥ x = x ∧ g⁻¹.1 *ᵥ x = x :=
  (Submonoid.mem_units_iff _ _).1 h

theorem mem_group_and_separating {r : ℝ} {g : GL (Fin n) K} (h : g ∈ bounded_linear_family L v r) : g ∈ G L K ∧ SeparatingLevelCoordinates v 1 g.1 ∧ SeparatingLevelCoordinates v 1 g⁻¹.1 := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 h
  have b := (Submonoid.mem_units_iff _ _).1 h2
  exact ⟨h1, b.1.1, b.2.1⟩

theorem exists_arithmetic_approximation {h : complex_coordinate_condition n K} {r : ℝ} {g : GL (Fin n) K} (hg : g ∈ preserves_product_and_polynomial L v h r) : ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s →
    Ari_100 v s x → ∃ y ∈ lo L h i, Ari_100 v s y ∧ Ari_100 v (|r| * s) (g.1 *ᵥ x - y) := ((Submonoid.mem_units_iff _ _).1 hg).1.2

end gen

section h_arg_10288
variable {l : ℕ} [Fact l.Prime]
theorem padic_prime_ne_zero : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
theorem one_le_prime_parameter_1 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
theorem one_le_prime_pow (β : ℕ) : (1 : ℝ) ≤ (l : ℝ) ^ β := one_le_pow₀ one_le_prime_parameter_1
end h_arg_10288

section weighted_monomial_mem
variable {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : rational_transform_condition_1 n l}
  (d : LocalMatrixAlgebraData L l c a β B δ w t)

theorem ad_eq_projection_mul_ad : ad L ℚ_[l] d.x = d.e₁ * ad L ℚ_[l] d.x := by
  conv_lhs => rw [← d.cut.2.2.2.1]
  exact ad_mul_vec_eq_mul_ad d.cut.1 d.x

theorem mem_zero_weight_of_projection_zero {y : complex_coordinate_condition n ℚ_[l]} (hy : d.e₁ *ᵥ y = 0) : y ∈ wt L d.x 0 := by
  rw [mem_weight_iff_ad_mul_vec]
  have hc : ∀ x, d.e₁ * ad L ℚ_[l] x = ad L ℚ_[l] x * d.e₁ := d.cut.1
  rw [ad_eq_projection_mul_ad d, hc, ← mulVec_mulVec, hy, mulVec_zero]; simp

theorem ad_commutes_auxiliary : ad L ℚ_[l] d.x * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * ad L ℚ_[l] d.x := by
  have h0 : ad L ℚ_[l] d.x *ᵥ d.h' = 0 := by simpa [mem_weight_iff_ad_mul_vec] using mem_zero_weight_of_projection_zero d d.cut.2.2.2.2
  have := finite_scale_index.L.ad_mul_vec_eq_commutator (L := L) d.x d.h'
  rw [h0, finite_scale_index.L.ad_zero_2] at this
  exact sub_eq_zero.1 this.symm

theorem ad_mul_projection_eq_zero_1 : ad L ℚ_[l] d.h' * d.e₁ = 0 := by
  have hc : ∀ x, d.e₁ * ad L ℚ_[l] x = ad L ℚ_[l] x * d.e₁ := d.cut.1
  rw [← hc, ← ad_mul_vec_eq_mul_ad d.cut.1, d.cut.2.2.2.2, finite_scale_index.L.ad_zero_2]

theorem torus_mul_vec_of_weight {i : ℤ} {y : complex_coordinate_condition n ℚ_[l]} (hy : y ∈ wt L d.x i) : d.t₀.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y :=
  d.tt.2.2 i y hy

theorem inverse_action_on_weight_space {i : ℤ} {y : complex_coordinate_condition n ℚ_[l]} (hy : y ∈ wt L d.x i) :
    d.t₀⁻¹.1 *ᵥ y = (l : ℚ_[l]) ^ (-((a : ℤ) * i)) • y := by
  have h1 : d.t₀⁻¹.1 *ᵥ (d.t₀.1 *ᵥ y) = y := by rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  rw [torus_mul_vec_of_weight d hy, mulVec_smul] at h1
  conv_rhs => rw [← h1]
  rw [smul_smul, _root_.zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ padic_prime_ne_zero), one_smul]

theorem commute_torus_of_commute_ad {M : transform_compatible n ℚ_[l]} (hM : M * ad L ℚ_[l] d.x = ad L ℚ_[l] d.x * M) :
    Commute d.t₀.1 M ∧ Commute d.t₀⁻¹.1 M := by
  constructor <;> refine matrix_ext_of_weight_spaces_1 d.ty.1.conjugate_matrix_action_bound.2.1 fun i _ y hy => ?_ <;> rw [← mulVec_mulVec, ← mulVec_mulVec]
  · rw [torus_mul_vec_of_weight d (mul_vec_mem_weight_space_1 hM hy), torus_mul_vec_of_weight d hy, mulVec_smul]
  · rw [inverse_action_on_weight_space d (mul_vec_mem_weight_space_1 hM hy), inverse_action_on_weight_space d hy, mulVec_smul]

theorem unit_and_inverse_fix_complement : d.t₀.1 * (1 - d.e₁) = 1 - d.e₁ ∧ d.t₀⁻¹.1 * (1 - d.e₁) = 1 - d.e₁ := by
  have hk : ∀ y, (1 - d.e₁) *ᵥ y ∈ wt L d.x 0 := fun y => mem_zero_weight_of_projection_zero d (by
    rw [mulVec_mulVec, mul_sub, mul_one, d.cut.2.1, sub_self, zero_mulVec])
  constructor <;> refine eq_of_mul_vec_eq fun y => ?_ <;> rw [← mulVec_mulVec]
  · rw [torus_mul_vec_of_weight d (hk y)]; simp
  · rw [inverse_action_on_weight_space d (hk y)]; simp

end weighted_monomial_mem

section h_arg_5786
variable {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : rational_transform_condition_1 n l}
  (d : LocalMatrixAlgebraData L l c a β B δ w t)

variable (L) in
def prime_weight_level_condition (l β prime_weight_condition_4 c : ℕ) [Fact l.Prime] : Prop := ∀ h, IntegralMatrixRealization L c h → Ari_100 (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ β) h → ∀ S : Set ℤ,
  ∃ π ∈ Algebra.adjoin ℚ {ad L ℚ_[l] h}, SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (((l : ℝ) ^ β) ^ prime_weight_condition_4) π ∧
    ∀ i, ∀ y ∈ wt L h i, (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = (0 : complex_coordinate_condition n ℚ_[l]))

theorem exists_bounded_weight_projectors {prime_weight_condition_4 : ℕ} (hg : prime_weight_level_condition L l β prime_weight_condition_4 c) : ∃ π : ℤ → transform_compatible n ℚ_[l], ∀ i,
    π i ∈ Algebra.adjoin ℚ {ad L ℚ_[l] d.x} ∧ SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (((l : ℝ) ^ β) ^ prime_weight_condition_4) (π i) ∧
    ∀ j, ∀ y ∈ wt L d.x j, (j = i → π i *ᵥ y = y) ∧ (j ≠ i → π i *ᵥ y = 0) := by
  have hc : n + 2 ≤ c := d.ok.1.1
  have hz : IntegralMatrixRealization L c d.x := integral_matrix_realization_mono d.ty.1.conjugate_matrix_action_bound.2.1 (by omega)
  have hb : Ari_100 (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ β) d.x := d.norm_sq_mul_pow_le_sum_of_squares.1 d.x (by simp)
  choose π hπ using fun i : ℤ => hg d.x hz hb {i}
  exact ⟨π, fun i => ⟨(hπ i).1, (hπ i).2.1, fun j y hy =>
    ⟨fun e => ((hπ i).2.2 j y hy).1 (by simp [e]), fun e => ((hπ i).2.2 j y hy).2 (by simpa using e)⟩⟩⟩

theorem matrix_eq_sum_weight_projectors (π : ℤ → transform_compatible n ℚ_[l]) (hπ : ∀ i j, ∀ y ∈ wt L d.x j, (j = i → π i *ᵥ y = y) ∧ (j ≠ i → π i *ᵥ y = 0))
    (f : ℤ → ℚ_[l]) {M : transform_compatible n ℚ_[l]} (hM : ∀ j, ∀ y ∈ wt L d.x j, M *ᵥ y = f j • y) :
    M = ∑ i ∈ Finset.Icc (-2 : ℤ) 2, f i • π i := by
  refine matrix_ext_of_weight_spaces_1 d.ty.1.conjugate_matrix_action_bound.2.1 fun j hj y hy => ?_
  rw [hM j y hy, Matrix.sum_mulVec, Finset.sum_eq_single j]
  · rw [smul_mulVec, (hπ j j y hy).1 rfl]
  · intro i _ hij; rw [smul_mulVec, (hπ i j y hy).2 (Ne.symm hij), smul_zero]
  · intro hj'; exact absurd (Finset.mem_Icc.2 (by simpa using hj)) hj'

theorem separating_coordinates_sum_smul {ι : Type} (s : Finset ι) (f : ι → ℚ_[l]) (π : ι → transform_compatible n ℚ_[l]) {R r : ℝ} (hR : 0 ≤ R)
    (hr : 0 ≤ r) (hf : ∀ i ∈ s, ‖f i‖ ≤ R) (hπ : ∀ i ∈ s, SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) r (π i)) :
    SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (R * r) (∑ i ∈ s, f i • π i) := fun p q => by
  rw [Matrix.sum_apply]
  exact log_sum_le_weighted_fibre_sum s (mul_nonneg hR hr) fun i hi => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact (map_mul _ _ _).trans_le (mul_le_mul (hf i hi) (hπ i hi p q) ((exists_homogeneous_polynomial_over_algebra l).ν.nonneg _) hR)

theorem norm_padic_zpow_le_sq {i : ℤ} (hi : i ∈ Finset.Icc (-2 : ℤ) 2) (s : ℤ) (hs : s = (a : ℤ) * i ∨ s = -((a : ℤ) * i)) :
    ‖(l : ℚ_[l]) ^ s‖ ≤ ((l : ℝ) ^ a) ^ 2 := by
  rw [Padic.norm_p_zpow, ← pow_mul, ← zpow_natCast]
  apply zpow_le_zpow_right₀ one_le_prime_parameter_1
  have := Finset.mem_Icc.1 hi
  have ha : (0 : ℤ) ≤ a := by positivity
  push_cast
  rcases hs with rfl | rfl <;> nlinarith

theorem inverse_matrix_weight_bound {prime_weight_condition_4 : ℕ} (hg : prime_weight_level_condition L l β prime_weight_condition_4 c) :
    SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ prime_weight_condition_4) d.t₀.1 ∧
    SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ prime_weight_condition_4) d.t₀⁻¹.1 := by
  obtain ⟨π, hπ⟩ := exists_bounded_weight_projectors d hg
  have hs := matrix_eq_sum_weight_projectors d π (fun i j y hy => (hπ i).2.2 j y hy)
  refine ⟨?_, ?_⟩
  · rw [hs (fun i => (l : ℚ_[l]) ^ ((a : ℤ) * i)) (fun j y hy => torus_mul_vec_of_weight d hy)]
    exact separating_coordinates_sum_smul _ _ _ (by positivity) (by positivity) (fun i hi => norm_padic_zpow_le_sq hi _ (Or.inl rfl))
      (fun i _ => (hπ i).2.1)
  · rw [hs (fun i => (l : ℚ_[l]) ^ (-((a : ℤ) * i))) (fun j y hy => inverse_action_on_weight_space d hy)]
    exact separating_coordinates_sum_smul _ _ _ (by positivity) (by positivity) (fun i hi => norm_padic_zpow_le_sq hi _ (Or.inr rfl))
      (fun i _ => (hπ i).2.1)

theorem exists_small_projection_correction {C : ℕ} {k : rational_transform_condition_1 n l} (hk : k ∈ d.P C) : k ∈ bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ (C * β))⁻¹ ∧ k ∈ smooth_mollifier_commutator_deriv_bound {d.e, w.1} ∧
    k ∈ preserves_product_and_polynomial L (exists_homogeneous_polynomial_over_algebra l) d.h' ((l : ℝ) ^ (a + C * β))⁻¹ ∧ k ∈ projection_sum_smul_eq_self (d.x - d.e *ᵥ d.x) := by
  simp only [LocalMatrixAlgebraData.P, Subgroup.mem_inf] at hk
  exact ⟨hk.1.1.1.1, hk.1.1.1.2, hk.2, hk.1.1.2⟩

theorem preserves_polynomial_inverse_scale {κ : rational_transform_condition_1 n l} (hκ : κ ∈ d.K') :
    κ ∈ bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) ‖(3 : ℚ_[l])‖ ∧ κ ∈ preserves_product_and_polynomial L (exists_homogeneous_polynomial_over_algebra l) d.h' ((l : ℝ) ^ a)⁻¹ := Subgroup.mem_inf.1 hκ

theorem mem_group_and_fix_vector : t ∈ G L ℚ_[l] ∧ t.1 *ᵥ d.h' = d.h' := by
  have h1 := Subgroup.mem_inf.1 d.tt.1
  have h2 : t ∈ smooth_mollifier_commutator_deriv_bound {δ.1} := mollifier_bound_antitone (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) h1.2
  exact ⟨h1.1, (stabilizer_and_inv_fix (Subgroup.mem_inf.1 ((d.ww.2.2 t h1.1).2.1 h2)).2).1⟩

end h_arg_5786

section h_arg_1045
variable {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : rational_transform_condition_1 n l}
  (d : LocalMatrixAlgebraData L l c a β B δ w t)

theorem ad_mul_projection_eq : ad L ℚ_[l] d.x * d.e = d.e * ad L ℚ_[l] (d.e *ᵥ d.x) := by
  have h1 := d.ty.1.mem.2.2.2.1
  rw [finite_scale_index.L.ad_sub_1, sub_mul, sub_eq_zero] at h1
  rw [h1]
  exact (d.ty.1.clear_denominators_of_polynomial_relation.2.2 (d.e *ᵥ d.x) (by rw [mulVec_mulVec, d.ty.1.clear_denominators_of_polynomial_relation.1])).1

theorem ad_annihilator_stable {z : complex_coordinate_condition n ℚ_[l]} (hz : ad L ℚ_[l] z * d.e = 0) :
    ad L ℚ_[l] (ad L ℚ_[l] d.x *ᵥ z) * d.e = 0 := by
  rw [finite_scale_index.L.ad_mul_vec_eq_commutator, sub_mul, mul_assoc, hz, mul_assoc, ad_mul_projection_eq d, ← mul_assoc (ad L ℚ_[l] z), hz]; simp

theorem projection_ad_mul_vec_eq_zero {z : complex_coordinate_condition n ℚ_[l]} (hz : ad L ℚ_[l] z * d.e = 0) : ad L ℚ_[l] (d.e *ᵥ d.x) *ᵥ z = 0 := by
  rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap, mulVec_mulVec, hz, zero_mulVec, neg_zero]

theorem ad_annihilator_stable_under_adjoin {p : transform_compatible n ℚ_[l]} (hp : p ∈ Algebra.adjoin ℚ {ad L ℚ_[l] d.x}) :
    ∀ z, ad L ℚ_[l] z * d.e = 0 → ad L ℚ_[l] (p *ᵥ z) * d.e = 0 := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx; subst hx
    exact fun z hz => ad_annihilator_stable d hz
  | algebraMap r =>
    intro z hz
    rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, finite_scale_index.L.ad_eq_structure_matrix, LinearMap.map_smul_of_tower,
      ← finite_scale_index.L.ad_eq_structure_matrix, smul_mul_assoc, hz, smul_zero]
  | add x y _ _ hx hy =>
    intro z hz; rw [add_mulVec, finite_scale_index.L.ad_add_3, add_mul, hx z hz, hy z hz, add_zero]
  | mul x y _ _ hx hy =>
    intro z hz; rw [← mulVec_mulVec]; exact hx _ (hy z hz)

theorem arithmetic_family_of_inverse_action {prime_weight_condition_4 C : ℕ} (hg : prime_weight_level_condition L l β prime_weight_condition_4 c) {k : rational_transform_condition_1 n l} (hk : k ∈ d.P C) (y : complex_coordinate_condition n ℚ_[l])
    (hy : ad L ℚ_[l] y * d.e = 0) (hb : Ari_100 (exists_homogeneous_polynomial_over_algebra l) 1 ((k * t)⁻¹.1 *ᵥ y)) :
    Ari_100 (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ β) (d.t₀⁻¹.1 *ᵥ y) := by
  obtain ⟨h_le_3296, h_arg_13718, -, h_arg_8741⟩ := exists_small_projection_correction d hk
  obtain ⟨h_loc_213, val_151, -⟩ := mem_group_and_separating h_le_3296
  obtain ⟨⟨h_loc_2998, h_arg_7490⟩, -, -⟩ := commutes_with_element_and_inverse h_loc_213
  have hce := commute_and_inv_commute h_arg_13718
  have pullback_vector_eq : d.e * k.1 = k.1 * d.e := hce.1 _ (by simp)
  have h_loc_24192 : d.e * k⁻¹.1 = k⁻¹.1 * d.e := hce.2 _ (by simp)
  have hx1 : k.1 *ᵥ (d.x - d.e *ᵥ d.x) = d.x - d.e *ᵥ d.x := (stabilizer_and_inv_fix h_arg_8741).1
  have h_lt_1098 : ∀ z, ad L ℚ_[l] z * d.e = 0 → ad L ℚ_[l] (k.1 *ᵥ z) * d.e = 0 := fun z hz => by
    rw [h_loc_2998.adjoint_matrix_eq (Units.mul_inv k) z, mul_assoc, ← h_loc_24192, ← mul_assoc, mul_assoc k.1, hz]; simp
  have h_loc_24469 : ad L ℚ_[l] (k⁻¹.1 *ᵥ y) * d.e = 0 := by
    rw [h_arg_7490.adjoint_matrix_eq (Units.inv_mul k) y, mul_assoc, ← pullback_vector_eq, ← mul_assoc, mul_assoc k⁻¹.1, hy]; simp
  have h_le_3285 : ∀ i z, ad L ℚ_[l] z * d.e = 0 → z ∈ wt L d.x i → k.1 *ᵥ z ∈ wt L d.x i := fun i z hz hzi => by
    rw [mem_weight_iff_ad_mul_vec] at *
    have hsplit : ad L ℚ_[l] d.x = ad L ℚ_[l] (d.x - d.e *ᵥ d.x) + ad L ℚ_[l] (d.e *ᵥ d.x) := by
      rw [← finite_scale_index.L.ad_add_3, sub_add_cancel]
    have hc1 : k.1 * ad L ℚ_[l] (d.x - d.e *ᵥ d.x) = ad L ℚ_[l] (d.x - d.e *ᵥ d.x) * k.1 := by
      rw [h_loc_2998, hx1]
    rw [hsplit, add_mulVec, projection_ad_mul_vec_eq_zero d (h_lt_1098 z hz), add_zero, mulVec_mulVec, ← hc1, ← mulVec_mulVec,
      finite_scale_index.L.ad_sub_1, sub_mulVec, projection_ad_mul_vec_eq_zero d hz, sub_zero, hzi, mulVec_smul]
  obtain ⟨π, hπ⟩ := exists_bounded_weight_projectors d hg
  have hs := matrix_eq_sum_weight_projectors d π (fun i j y hy => (hπ i).2.2 j y hy)
  have h1 : (1 : transform_compatible n ℚ_[l]) = ∑ i ∈ Finset.Icc (-2 : ℤ) 2, (1 : ℚ_[l]) • π i :=
    hs (fun _ => 1) (fun j y _ => by rw [one_mulVec, one_smul])
  have h_loc_19231 : ∀ i z, π i *ᵥ z ∈ wt L d.x i := fun i z => by
    have : ad L ℚ_[l] d.x * π i = (i : ℚ_[l]) • π i := matrix_ext_of_weight_spaces_1 d.ty.1.conjugate_matrix_action_bound.2.1 fun j _ y hy => by
      rw [← mulVec_mulVec, smul_mulVec]
      by_cases hji : j = i
      · subst hji; rw [(hπ j).2.2 j y hy |>.1 rfl]; exact (mem_weight_iff_ad_mul_vec.1 hy)
      · rw [((hπ i).2.2 j y hy).2 hji, mulVec_zero, smul_zero]
    rw [mem_weight_iff_ad_mul_vec, mulVec_mulVec, this, smul_mulVec]
  have hcomm : ∀ z, ad L ℚ_[l] z * d.e = 0 → d.t₀⁻¹.1 *ᵥ (k.1 *ᵥ z) = k.1 *ᵥ (d.t₀⁻¹.1 *ᵥ z) := fun z hz => by
    have hz' : z = ∑ i ∈ Finset.Icc (-2 : ℤ) 2, π i *ᵥ z := by
      conv_lhs => rw [← one_mulVec z, h1]
      rw [Matrix.sum_mulVec]; simp only [one_smul]
    rw [hz', Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inverse_action_on_weight_space d (h_le_3285 i _ (ad_annihilator_stable_under_adjoin d (hπ i).1 z hz) (h_loc_19231 i z)), inverse_action_on_weight_space d (h_loc_19231 i z), mulVec_smul]
  have hm := d.norm_sq_mul_pow_le_sum_of_squares.2.2.2.1
  have heq : d.t₀⁻¹.1 *ᵥ (k⁻¹.1 *ᵥ y) = (d.t₀⁻¹ * t).1 *ᵥ ((k * t)⁻¹.1 *ᵥ y) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul]
    congr 2; group
  have hy' : y = k.1 *ᵥ (k⁻¹.1 *ᵥ y) := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  rw [hy', hcomm _ h_loc_24469, heq]
  have := val_151.exi_110 (hm.exi_110 hb (by positivity) zero_le_one) zero_le_one (by positivity)
  simpa using this

end h_arg_1045

section h_arg_6448
variable {n : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : rational_transform_condition_1 n l}
  (d : LocalMatrixAlgebraData L l c a β B δ w t)

theorem separating_coordinates_sub {r : ℝ} {A B' : transform_compatible n ℚ_[l]} (ha : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) r A) (hb : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) r B') : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) r (A - B') :=
  fun i => arithmetic_function_sub (ha i) (hb i)

variable (L) in
def padic_vector_bound (h' y : complex_coordinate_condition n ℚ_[l]) (s e : ℝ) : Prop := ∃ z ∈ lo L h' 0, Ari_100 (exists_homogeneous_polynomial_over_algebra l) s z ∧ Ari_100 (exists_homogeneous_polynomial_over_algebra l) e (y - z)

theorem prime_matrix_bound_smul {h' : complex_coordinate_condition n ℚ_[l]} {g : rational_transform_condition_1 n l} {r ρ s e : ℝ} {y : complex_coordinate_condition n ℚ_[l]} (hg : g ∈ preserves_product_and_polynomial L (exists_homogeneous_polynomial_over_algebra l) h' r)
    (hg1 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) 1 g.1) (hr : |r| ≤ ρ) (hs : 0 ≤ s) (he : ρ * s ≤ e) (h : padic_vector_bound L h' y s e) :
    padic_vector_bound L h' (g.1 *ᵥ y) s e := by
  obtain ⟨z, hz, hzs, hyz⟩ := h
  obtain ⟨z', hz', h_arg_13319, h_ne_zero_105⟩ := exists_arithmetic_approximation hg 0 z hz s hs hzs
  have he0 : 0 ≤ e := le_trans (mul_nonneg ((abs_nonneg r).trans hr) hs) he
  refine ⟨z', hz', h_arg_13319, ?_⟩
  have : g.1 *ᵥ y - z' = g.1 *ᵥ (y - z) + (g.1 *ᵥ z - z') := by rw [mulVec_sub]; abel
  rw [this]
  refine Ari_100.add ?_ (arithmetic_function_family_mono_1 h_ne_zero_105 ((mul_le_mul_of_nonneg_right hr hs).trans he))
  simpa using hg1.exi_110 hyz zero_le_one he0

theorem prime_matrix_level_estimate {h' : complex_coordinate_condition n ℚ_[l]} {M : transform_compatible n ℚ_[l]} {b s e : ℝ} {y : complex_coordinate_condition n ℚ_[l]}
    (hM : M * ad L ℚ_[l] h' = ad L ℚ_[l] h' * M) (hMb : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) b M) (hb : 0 ≤ b) (hs : 0 ≤ s) (he : 0 ≤ e)
    (h : padic_vector_bound L h' y s e) : padic_vector_bound L h' (M *ᵥ y) (b * s) (b * e) := by
  obtain ⟨z, hz, hzs, hyz⟩ := h
  exact ⟨M *ᵥ z, mul_vec_mem_low hM 0 hz, hMb.exi_110 hzs hb hs, by rw [← mulVec_sub]; exact hMb.exi_110 hyz hb he⟩

theorem separating_coordinates_conjugate_bound {prime_weight_condition_4 C : ℕ} (hg : prime_weight_level_condition L l β prime_weight_condition_4 c) {k k' κ : rational_transform_condition_1 n l} (hk : k ∈ d.P C) (hk' : k' ∈ d.P C)
    (hκ : κ ∈ d.K') :
    has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) (((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * prime_weight_condition_4 + 3)) ((k * t) * κ * (k' * t)⁻¹) ∧
    SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (((l : ℝ) ^ β) ^ 3) (((k * t) * κ * (k' * t)⁻¹).1 * (1 - d.e₁)) ∧
    ∀ y ∈ lo L d.h' 0, Ari_100 (exists_homogeneous_polynomial_over_algebra l) 1 y → ∃ y' ∈ lo L d.h' 0,
      Ari_100 (exists_homogeneous_polynomial_over_algebra l) (((l : ℝ) ^ β) ^ 3 / (l : ℝ) ^ a) (((k * t) * κ * (k' * t)⁻¹).1 *ᵥ y - y') := by
  set g := (k * t) * κ * (k' * t)⁻¹ with h_arg_11927
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := one_le_prime_pow β
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  obtain ⟨h_le_3296, -, hkp, -⟩ := exists_small_projection_correction d hk
  obtain ⟨h_loc_1992, -, h_arg_9626, -⟩ := exists_small_projection_correction d hk'
  obtain ⟨h_loc_12557, h_lt_653⟩ := preserves_polynomial_inverse_scale d hκ
  obtain ⟨h_loc_213, val_151, hki⟩ := mem_group_and_separating h_le_3296
  obtain ⟨h_loc_13637, h_loc_4498, h_arg_6973⟩ := mem_group_and_separating h_loc_1992
  obtain ⟨h_loc_23369, h_le_1469, h_le_1973⟩ := mem_group_and_separating h_loc_12557
  obtain ⟨h_le_4013, h_loc_3150⟩ := mem_group_and_fix_vector d
  obtain ⟨⟨h_loc_19150, h_arg_14702⟩, htc, h_arg_7506⟩ := commutes_with_element_and_inverse h_le_4013
  have h_cont_126 := (commutes_with_element_and_inverse h_loc_213).2
  have h_ge_5 := (commutes_with_element_and_inverse h_loc_13637).2
  have h_loc_20864 := (commutes_with_element_and_inverse h_loc_23369).2
  have ce : ∀ {M : transform_compatible n ℚ_[l]}, (∀ z ∈ exists_common_valuation_denominator L ℚ_[l], z * M = M * z) → Commute d.e₁ M := fun h => h _ d.cut.1
  have h_loc_17840 : d.e₁ * ad L ℚ_[l] d.x = ad L ℚ_[l] d.x * d.e₁ := d.cut.1 d.x
  have h_loc_5888 := commute_torus_of_commute_ad d h_loc_17840
  have h_loc_5267 : (d.t₀⁻¹ * t).1 = d.t₀⁻¹.1 * t.1 := Units.val_mul _ _
  have h_loc_16623 : (d.t₀⁻¹ * t)⁻¹.1 = t⁻¹.1 * d.t₀.1 := by rw [_root_.mul_inv_rev, inv_inv, Units.val_mul]
  have ht : t.1 = d.t₀.1 * (d.t₀⁻¹ * t).1 := by rw [← Units.val_mul, mul_inv_cancel_left]
  have hti : t⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 := by rw [← Units.val_mul]; congr 1; group
  have FilteredCoefficientConditions : Commute d.e₁ (d.t₀⁻¹ * t).1 := by rw [h_loc_5267]; exact h_loc_5888.2.symm.mul_right (ce htc)
  have h_loc_19722 : Commute d.e₁ (d.t₀⁻¹ * t)⁻¹.1 := by rw [h_loc_16623]; exact (ce h_arg_7506).mul_right h_loc_5888.1.symm
  have hm := d.norm_sq_mul_pow_le_sum_of_squares.2.2.2.1
  have hmi := d.norm_sq_mul_pow_le_sum_of_squares.2.2.2.2
  have h_loc_13295 := inverse_matrix_weight_bound d hg
  have denominator_mul_height_le_prod : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ prime_weight_condition_4 * (l : ℝ) ^ β) t.1 := by
    rw [ht]; exact h_loc_13295.1.mul hm (by positivity) analytic_polynomial_condition_of_special_linear
  have h_loc_5019 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ β * (((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ prime_weight_condition_4)) t⁻¹.1 := by
    rw [hti]; exact hmi.mul h_loc_13295.2 analytic_polynomial_condition_of_special_linear (by positivity)
  have hg1 : g.1 = k.1 * t.1 * κ.1 * (t⁻¹.1 * k'⁻¹.1) := by rw [h_arg_11927]; simp only [_root_.mul_inv_rev, Units.val_mul]
  have h_le_4874 : g⁻¹.1 = k'.1 * t.1 * κ⁻¹.1 * (t⁻¹.1 * k⁻¹.1) := by
    rw [h_arg_11927]; simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc]
  have lie_trace_nondegeneracy : ∀ {P Q R S U : transform_compatible n ℚ_[l]} {X Y : ℝ}, 0 ≤ X → 0 ≤ Y → SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) 1 P → SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) X Q →
      SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) 1 R → SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) Y S → SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) 1 U → SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (X * Y) (P * Q * R * (S * U)) :=
    fun hX hY hP hQ hR hS hU => by
      simpa using ((hP.mul hQ zero_le_one hX).mul hR (mul_nonneg zero_le_one hX) zero_le_one).mul
        (hS.mul hU hY zero_le_one) (mul_nonneg (mul_nonneg zero_le_one hX) zero_le_one) (mul_nonneg hY zero_le_one)
  have hXY : ((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ prime_weight_condition_4 * (l : ℝ) ^ β * ((l : ℝ) ^ β * (((l : ℝ) ^ a) ^ 2 *
      ((l : ℝ) ^ β) ^ prime_weight_condition_4)) ≤ ((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * prime_weight_condition_4 + 3) := by
    have : ((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ prime_weight_condition_4 * (l : ℝ) ^ β * ((l : ℝ) ^ β * (((l : ℝ) ^ a) ^ 2 *
      ((l : ℝ) ^ β) ^ prime_weight_condition_4)) = ((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * prime_weight_condition_4 + 2) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 (by omega)) (by positivity)
  have hlo_107 : ∀ {M : transform_compatible n ℚ_[l]}, Commute d.e₁ M → Commute (1 - d.e₁) M := fun h => (Commute.one_left _).sub_left h
  have hY : Commute (1 - d.e₁) ((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1 * k'⁻¹.1) :=
    hlo_107 (((FilteredCoefficientConditions.mul_right (ce h_loc_20864.1)).mul_right h_loc_19722).mul_right (ce h_ge_5.2))
  have h1 : d.t₀⁻¹.1 * (k'⁻¹.1 * (1 - d.e₁)) = k'⁻¹.1 * (1 - d.e₁) := by
    rw [← (hlo_107 (ce h_ge_5.2)).eq, ← mul_assoc, (unit_and_inverse_fix_complement d).2]
  have hE : g.1 * (1 - d.e₁) = k.1 * ((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1) * (k'⁻¹.1 * (1 - d.e₁)) := by
    calc _ = k.1 * (d.t₀.1 * (((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1 * k'⁻¹.1) * (1 - d.e₁))) := by
          rw [hg1, ht, hti]; simp only [mul_assoc]; rw [h1]
      _ = k.1 * (((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1 * k'⁻¹.1) * (1 - d.e₁)) := by
          rw [← hY.eq, ← mul_assoc d.t₀.1, (unit_and_inverse_fix_complement d).1]
      _ = _ := by simp only [mul_assoc]
  have h_loc_3752 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ β) (1 - d.e₁) := separating_coordinates_sub (separating_coordinates_mono_1 separating_identity hb1) d.norm_sq_mul_pow_le_sum_of_squares.2.2.1
  have h_loc_10779 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ β * 1 * (l : ℝ) ^ β) ((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1) :=
    (hm.mul h_le_1469 analytic_polynomial_condition_of_special_linear zero_le_one).mul hmi (by positivity) analytic_polynomial_condition_of_special_linear
  have h_loc_23507 : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) (1 * (l : ℝ) ^ β) (k'⁻¹.1 * (1 - d.e₁)) := h_arg_6973.mul h_loc_3752 zero_le_one analytic_polynomial_condition_of_special_linear
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hg1]; exact separating_coordinates_mono_1 (lie_trace_nondegeneracy (by positivity) (by positivity) val_151 denominator_mul_height_le_prod h_le_1469 h_loc_5019 h_arg_6973) hXY
  · rw [h_le_4874]; exact separating_coordinates_mono_1 (lie_trace_nondegeneracy (by positivity) (by positivity) h_loc_4498 denominator_mul_height_le_prod h_le_1973 h_loc_5019 hki) hXY
  · rw [hE]
    exact separating_coordinates_mono_1 ((val_151.mul h_loc_10779 zero_le_one (by positivity)).mul h_loc_23507 (by positivity) (by positivity))
      (le_of_eq (by ring))
  · intro y hy hy1
    have hlo_200 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
    have hr1 : |((l : ℝ) ^ a)⁻¹| ≤ ((l : ℝ) ^ a)⁻¹ := le_of_eq (abs_of_pos (inv_pos.2 (pow_pos hlo_200 _)))
    have rea_104 : |((l : ℝ) ^ (a + C * β))⁻¹| ≤ ((l : ℝ) ^ a)⁻¹ := by
      rw [abs_of_pos (inv_pos.2 (pow_pos hlo_200 _))]; exact inv_anti₀ (pow_pos hlo_200 _) (pow_le_pow_right₀ one_le_prime_parameter_1 (by omega))
    have hw0 : ∀ u : complex_coordinate_condition n ℚ_[l], d.e₁ *ᵥ u ∈ lo L d.h' 0 := fun u =>
      weight_mem_lower_filtration le_rfl (by rw [mem_weight_iff_ad_mul_vec, mulVec_mulVec, ad_mul_projection_eq_zero_1 d, zero_mulVec]; simp)
    have h_loc_8439 : (1 - d.e₁) *ᵥ y ∈ lo L d.h' 0 := by
      rw [sub_mulVec, one_mulVec]; exact Submodule.sub_mem _ hy (hw0 y)
    have h_loc_17301 : Ari_100 (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ β * 1) ((1 - d.e₁) *ᵥ y) := h_loc_3752.exi_110 hy1 analytic_polynomial_condition_of_special_linear zero_le_one
    have s0 : padic_vector_bound L d.h' ((1 - d.e₁) *ᵥ y) ((l : ℝ) ^ β) (((l : ℝ) ^ a)⁻¹ * (l : ℝ) ^ β) :=
      ⟨_, h_loc_8439, by simpa using h_loc_17301, by rw [sub_self]; exact arithmetic_family_zero (by positivity)⟩
    have h_loc_14391 : Commute t.1 (ad L ℚ_[l] d.h') := by show _ = _; rw [h_loc_19150, h_loc_3150]
    have h_loc_6734 : t⁻¹.1 *ᵥ d.h' = d.h' := by
      conv_lhs => rw [← h_loc_3150]
      rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
    have h_loc_7830 : Commute t⁻¹.1 (ad L ℚ_[l] d.h') := by show _ = _; rw [h_arg_14702, h_loc_6734]
    have h_loc_15477 := commute_torus_of_commute_ad d (M := ad L ℚ_[l] d.h') (ad_commutes_auxiliary d).symm
    have h_loc_16495 : Commute (d.t₀⁻¹ * t).1 (ad L ℚ_[l] d.h') := by rw [h_loc_5267]; exact h_loc_15477.2.mul_left h_loc_14391
    have h_loc_17233 : Commute (d.t₀⁻¹ * t)⁻¹.1 (ad L ℚ_[l] d.h') := by rw [h_loc_16623]; exact h_loc_7830.mul_left h_loc_15477.1
    have s1 := prime_matrix_bound_smul (Subgroup.inv_mem _ h_arg_9626) h_arg_6973 rea_104 analytic_polynomial_condition_of_special_linear le_rfl s0
    have s2 := prime_matrix_level_estimate h_loc_17233.eq hmi analytic_polynomial_condition_of_special_linear analytic_polynomial_condition_of_special_linear (by positivity) s1
    have mul_vec_eq_zero_of_det_ne_zero := prime_matrix_bound_smul h_lt_653 h_le_1469 hr1 (by positivity) (le_of_eq (by ring)) s2
    have determinant_product_equations_of_pos := prime_matrix_level_estimate h_loc_16495.eq hm analytic_polynomial_condition_of_special_linear (by positivity) (by positivity) mul_vec_eq_zero_of_det_ne_zero
    have det_102 := prime_matrix_bound_smul hkp val_151 rea_104 (by positivity) (le_of_eq (by ring)) determinant_product_equations_of_pos
    obtain ⟨z, hz, -, hwz⟩ := det_102
    have hw : k.1 *ᵥ ((d.t₀⁻¹ * t).1 *ᵥ (κ.1 *ᵥ ((d.t₀⁻¹ * t)⁻¹.1 *ᵥ (k'⁻¹.1 *ᵥ ((1 - d.e₁) *ᵥ y))))) =
        (g.1 * (1 - d.e₁)) *ᵥ y := by rw [hE]; simp only [mulVec_mulVec, mul_assoc]
    have ConjugatePeriodLattice : Commute d.e₁ g.1 := by
      rw [hg1]
      exact (((ce h_cont_126.1).mul_right (ce htc)).mul_right (ce h_loc_20864.1)).mul_right ((ce h_arg_7506).mul_right (ce h_ge_5.2))
    refine ⟨g.1 *ᵥ (d.e₁ *ᵥ y) + z, Submodule.add_mem _ ?_ hz, ?_⟩
    · rw [mulVec_mulVec, ← ConjugatePeriodLattice.eq, ← mulVec_mulVec]; exact hw0 _
    · have : g.1 *ᵥ y - (g.1 *ᵥ (d.e₁ *ᵥ y) + z) = (g.1 * (1 - d.e₁)) *ᵥ y - z := by
        rw [← mulVec_mulVec, sub_mulVec, one_mulVec, mulVec_sub]; abel
      rw [this, ← hw]
      exact arithmetic_function_family_mono_1 hwz (le_of_eq (by ring))

end h_arg_6448

theorem intermediate_field_of_extension (hG : exists_adjoint_weight_projector) : tagged_matrix_inverse_separation_condition := by
  intro c
  obtain ⟨prime_weight_condition_4, h_le_7729⟩ := hG c
  refine ⟨0, fun C _ => ⟨2 * prime_weight_condition_4 + 3, fun n L l _ a β B δ w t d => ?_⟩⟩
  have hg : prime_weight_level_condition L l β prime_weight_condition_4 c := h_le_7729 n L ℚ_[l] (exists_homogeneous_polynomial_over_algebra l) _ d.ok.1
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := one_le_prime_pow β
  have e1 : (l : ℝ) ^ (4 * a + (2 * prime_weight_condition_4 + 3) * β) = ((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * prime_weight_condition_4 + 3) := by
    rw [pow_add, pow_mul', pow_mul']
  have e2 : (l : ℝ) ^ ((2 * prime_weight_condition_4 + 3) * β) = ((l : ℝ) ^ β) ^ (2 * prime_weight_condition_4 + 3) := by rw [pow_mul']
  intro k hk
  refine ⟨fun k' hk' κ hκ => ?_, fun y hy hb => ?_⟩
  · try intro g
    obtain ⟨h1, h2, h3⟩ := separating_coordinates_conjugate_bound d hg hk hk' hκ
    refine ⟨by rw [e1]; exact h1, by rw [e2]; exact separating_coordinates_mono_1 h2 (pow_le_pow_right₀ hb1 (by omega)),
      fun y hy hy1 => ?_⟩
    obtain ⟨y', hy', h⟩ := h3 y hy hy1
    refine ⟨y', hy', arithmetic_function_family_mono_1 h ?_⟩
    rw [e2]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hb1 (by omega)) (by positivity)
  · rw [e2]; exact arithmetic_function_family_mono_1 (arithmetic_family_of_inverse_action d hg hk y hy hb) (le_self_pow₀ hb1 (by omega))

end finite_scale_index.finitary_prime_condition
