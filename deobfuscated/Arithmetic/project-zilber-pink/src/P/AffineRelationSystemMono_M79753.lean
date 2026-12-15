import Mathlib
import P.AffineRelationSystem_M94191

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valuation_matrix_subring
open Matrix
open integral_matrix_polynomial_bound (intermediate_field_of_polynomial_hypotheses)

section
variable {n : ℕ} (L : IntegralLieBracket n) {R : Type} [CommRing R]

theorem adjoint_add (x y : Fin n → R) : ad L R (x + y) = ad L R x + ad L R y := by
  simp [ad, add_smul, Finset.sum_add_distrib]

theorem ad_sub_apply (x y : Fin n → R) : ad L R (x - y) = ad L R x - ad L R y := by
  simp [ad, sub_smul, Finset.sum_sub_distrib]

theorem ad_smul_6 (a : R) (x : Fin n → R) : ad L R (a • x) = a • ad L R x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem structure_constant_commutator_entry (i j a b : Fin n) :
    ∑ k, ((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R) =
      ∑ m, ((L.c i a m : ℤ) : R) * ((L.c j m b : ℤ) : R) - ∑ m, ((L.c j a m : ℤ) : R) * ((L.c i m b : ℤ) : R) := by
  have h := congrFun (congrFun (L.jac i j) a) b
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  have h' := congrArg (Int.cast : ℤ → R) h
  push_cast at h'
  rw [← h']

theorem sum_triple_rotate_1 {M : Type} [AddCommMonoid M] (F : Fin n → Fin n → Fin n → M) :
    ∑ k, ∑ i, ∑ j, F k i j = ∑ i, ∑ j, ∑ k, F k i j := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem ad_bracket_eq_commutator (z x : Fin n → R) :
    ad L R (ad L R z *ᵥ x) = ad L R z * ad L R x - ad L R x * ad L R z := by
  ext a b
  simp only [ad, Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    mulVec, dotProduct, smul_eq_mul]
  have e1 : ∀ m, (∑ i, z i * ((L.c i a m : ℤ) : R)) * (∑ j, x j * ((L.c j m b : ℤ) : R)) =
      ∑ i, ∑ j, z i * x j * (((L.c i a m : ℤ) : R) * ((L.c j m b : ℤ) : R)) := by
    intro m; rw [Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∀ m, (∑ j, x j * ((L.c j a m : ℤ) : R)) * (∑ i, z i * ((L.c i m b : ℤ) : R)) =
      ∑ i, ∑ j, z i * x j * (((L.c j a m : ℤ) : R) * ((L.c i m b : ℤ) : R)) := by
    intro m; rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have spe_100 : ∀ k, (∑ j, (∑ i, z i * ((L.c i k j : ℤ) : R)) * x j) * ((L.c k a b : ℤ) : R) =
      ∑ i, ∑ j, z i * x j * (((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R)) := by
    intro k; simp only [Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e1, e2, spe_100]
  rw [sum_triple_rotate_1 (fun k i j => z i * x j * (((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R))),
    sum_triple_rotate_1 (fun m i j => z i * x j * (((L.c i a m : ℤ) : R) * ((L.c j m b : ℤ) : R))),
    sum_triple_rotate_1 (fun m i j => z i * x j * (((L.c j a m : ℤ) : R) * ((L.c i m b : ℤ) : R))), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, structure_constant_commutator_entry]
end

section
variable {n : ℕ} (L : IntegralLieBracket n)

theorem ad_zero_4 (R : Type) [CommRing R] : ad L R (0 : Fin n → R) = 0 := by simp [ad]

theorem cubic_nilpotent_gives_automorphism (Z : Fin n → ℂ) (h3 : ad L ℂ Z ^ 3 = 0) : Lie.ProductFieldAutomorphism L (Lie.analytic_matrix_criterion L Z) := by
  unfold Lie.analytic_matrix_criterion
  set D := ad L ℂ Z with hD
  have d3 : D * (D * D) = 0 := by rw [← h3, pow_succ, pow_two, mul_assoc]
  have h_loc_2292 : ∀ X : transform_compatible n ℂ, D * (D * (D * X)) = 0 := fun X => by
    rw [← mul_assoc, ← mul_assoc, mul_assoc D D D, d3, zero_mul]
  have h_loc_12264 : D * D * D = 0 := by rw [mul_assoc, d3]
  have wed_100 : ∀ y, ad L ℂ (D *ᵥ y) = D * ad L ℂ y - ad L ℂ y * D := fun y => ad_bracket_eq_commutator L Z y
  constructor
  · refine ⟨⟨1 + D + (2:ℂ)⁻¹ • D ^ 2, 1 - D + (2:ℂ)⁻¹ • D ^ 2, ?_, ?_⟩, rfl⟩ <;>
    simp only [pow_two, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_smul, mul_assoc, d3, h_loc_2292, smul_zero, mul_zero, zero_mul, add_zero] <;> module
  · intro x
    have h0 : ad L ℂ (D *ᵥ (D *ᵥ (D *ᵥ x))) = 0 := by
      rw [mulVec_mulVec, mulVec_mulVec, h_loc_12264, zero_mulVec, ad_zero_4]
    have h1 : ad L ℂ (D *ᵥ (D *ᵥ (D *ᵥ (D *ᵥ x)))) = 0 := by
      rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, h_loc_12264, zero_mul, zero_mulVec, ad_zero_4]
    rw [wed_100, wed_100, wed_100] at h0
    rw [wed_100, wed_100, wed_100, wed_100] at h1
    have a3 : D * (D * (ad L ℂ x * D)) = D * (ad L ℂ x * (D * D)) := by
      have e : (3:ℂ) • (D * (ad L ℂ x * (D * D)) - D * (D * (ad L ℂ x * D))) = 0 := by
        rw [← h0]; simp only [mul_sub, sub_mul, mul_assoc, d3, h_loc_2292, mul_zero, zero_mul]; module
      rw [smul_eq_zero] at e
      rcases e with e | e
      · norm_num at e
      · exact (sub_eq_zero.mp e).symm
    have analytic_complexity_bound : D * (D * (ad L ℂ x * (D * D))) = 0 := by
      have e : (6:ℂ) • (D * (D * (ad L ℂ x * (D * D)))) = 0 := by
        rw [← h1]; simp only [mul_sub, sub_mul, mul_assoc, d3, h_loc_2292, mul_zero, zero_mul]; module
      rw [smul_eq_zero] at e
      rcases e with e | e
      · norm_num at e
      · exact e
    have exists_uniform_factorial_threshold : (1 + D + (2:ℂ)⁻¹ • D ^ 2) *ᵥ x = x + D *ᵥ x + (2:ℂ)⁻¹ • (D *ᵥ (D *ᵥ x)) := by
      rw [add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
    rw [exists_uniform_factorial_threshold, adjoint_add, adjoint_add, ad_smul_6, wed_100, wed_100, wed_100]
    simp only [pow_two, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_smul, smul_sub, smul_add, mul_assoc, d3, h_loc_2292, analytic_complexity_bound, a3, smul_zero, mul_zero, zero_mul]
    module
end

section
theorem product_field_automorphism_inv {N : ℕ} (L : IntegralLieBracket N) {R : Type} [CommRing R] (g : transform_compatible N R) (hg : Lie.ProductFieldAutomorphism L g) :
    Lie.ProductFieldAutomorphism L g⁻¹ := by
  obtain ⟨hu, hc⟩ := hg
  have hd : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp hu
  have e : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hd
  have e' : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hd
  refine ⟨Matrix.isUnit_nonsing_inv_iff.mpr hu, fun x => ?_⟩
  have h1 := hc (g⁻¹ *ᵥ x)
  rw [mulVec_mulVec, e, one_mulVec] at h1
  calc g⁻¹ * ad L R x = g⁻¹ * (ad L R x * g) * g⁻¹ := by simp only [mul_assoc, e, mul_one]
    _ = g⁻¹ * (g * ad L R (g⁻¹ *ᵥ x)) * g⁻¹ := by rw [h1]
    _ = ad L R (g⁻¹ *ᵥ x) * g⁻¹ := by simp only [← mul_assoc, e', one_mul]

theorem affine_relation_top_subring (m : ℕ) : growth_subalgebra.AffineRelationSystem m (⊤ : Subring ℂ) :=
  ⟨((m.factorial : ℂ))⁻¹, trivial, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero m)⟩

theorem group_factorization_exists (hR : growth_subalgebra.siegel_family_number_field_valuation_condition) (hA : growth_subalgebra.zilber_pink_height_bound_13) {N l : ℕ} (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis N l) (hs : growth_subalgebra.Std H) :
    ∃ S : Finset (transform_compatible N ℚ), ∀ g : transform_compatible N ℂ, Lie.ProductFieldAutomorphism H.L g → ∃ δ ∈ S, ∃ k ∈ growth_subalgebra.G H ⊤ ⊤, g = k * intermediate_field_of_polynomial_hypotheses δ := by
  classical
  obtain ⟨c, -, hc⟩ := hR N l H hs
  obtain ⟨c', -, hc'⟩ := hA N l H hs
  obtain ⟨𝒟, -, h_loc_11149⟩ := hc' ⊤
  refine ⟨𝒟.image fun δ => ((c'.factorial : ℚ)) • (δ.map (Int.cast : ℤ → ℚ))⁻¹, fun g hg => ?_⟩
  obtain ⟨δ, ⟨hδ, k, hk, e⟩, -⟩ := (h_loc_11149 ℂ (affine_relation_top_subring c') g⁻¹).mp (product_field_automorphism_inv H.L g hg)
  obtain ⟨hKG, hG, -⟩ := hc ⊤ ℂ ⊤ (affine_relation_top_subring c)
  rw [hKG] at hk
  obtain ⟨-, -, k', hk', hkk'⟩ := hG k hk
  have h_le_1461 : k' * k = 1 := mul_eq_one_comm.mp hkk'
  have hd : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp hg.1
  have e' : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hd
  set h_loc_12572 : transform_compatible N ℚ := δ.map (Int.cast : ℤ → ℚ) with h_le_5650
  have hC : h_loc_12572.map (Rat.cast : ℚ → ℂ) = δ.map (Int.cast : ℤ → ℂ) := by
    ext i j; simp [h_le_5650]
  set f : ℂ := (c'.factorial : ℂ) with hf
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by rw [hf]; exact_mod_cast Nat.factorial_ne_zero c'
  have hB : δ.map (Int.cast : ℤ → ℂ) * (k * g) = f • 1 := by
    rw [← mul_assoc, ← e, smul_mul_assoc, e']
  have h_loc_14991 : (δ.map (Int.cast : ℤ → ℂ)).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hB
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at this
    exact pow_ne_zero _ eq_zero_of_rat_mul_integral this.symm
  have h_ne_zero_250 : IsUnit h_loc_12572.det := by
    refine isUnit_iff_ne_zero.mpr fun h0 => h_loc_14991 ?_
    have hm := RingHom.map_det (Rat.castHom ℂ) h_loc_12572
    rw [RingHom.mapMatrix_apply, Rat.coe_castHom, hC] at hm
    rw [← hm, h0, Rat.cast_zero]
  refine ⟨(c'.factorial : ℚ) • h_loc_12572⁻¹, Finset.mem_image.mpr ⟨δ, hδ, rfl⟩, k', hk', ?_⟩
  have hq : intermediate_field_of_polynomial_hypotheses ((c'.factorial : ℚ) • h_loc_12572⁻¹) = k * g := by
    have hu : IsUnit (δ.map (Int.cast : ℤ → ℂ)).det := isUnit_iff_ne_zero.mpr h_loc_14991
    have h2 : δ.map (Int.cast : ℤ → ℂ) * intermediate_field_of_polynomial_hypotheses ((c'.factorial : ℚ) • h_loc_12572⁻¹) = f • 1 := by
      have : intermediate_field_of_polynomial_hypotheses ((c'.factorial : ℚ) • h_loc_12572⁻¹) = f • (h_loc_12572⁻¹).map (Rat.cast : ℚ → ℂ) := by
        ext i j; simp [intermediate_field_of_polynomial_hypotheses, hf]
      have hmul : (h_loc_12572 * h_loc_12572⁻¹).map (Rat.castHom ℂ) = h_loc_12572.map (Rat.castHom ℂ) * (h_loc_12572⁻¹).map (Rat.castHom ℂ) :=
        Matrix.map_mul
      rw [Matrix.mul_nonsing_inv _ h_ne_zero_250, Matrix.map_one _ (map_zero _) (map_one _)] at hmul
      simp only [Rat.coe_castHom] at hmul
      rw [this, mul_smul_comm, ← hC, ← hmul]
    calc intermediate_field_of_polynomial_hypotheses ((c'.factorial : ℚ) • h_loc_12572⁻¹) = (δ.map (Int.cast : ℤ → ℂ))⁻¹ * (δ.map (Int.cast : ℤ → ℂ) * intermediate_field_of_polynomial_hypotheses ((c'.factorial : ℚ) • h_loc_12572⁻¹)) := by
          rw [← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
      _ = (δ.map (Int.cast : ℤ → ℂ))⁻¹ * (δ.map (Int.cast : ℤ → ℂ) * (k * g)) := by rw [h2, hB]
      _ = k * g := by rw [← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
  rw [hq, ← mul_assoc, h_le_1461, one_mul]
end

section
variable {N l : ℕ} (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis N l) {R : Type} [CommRing R] (μ : Fin l → ℤ)

def is_admissible_transform (g : transform_compatible N R) : Prop := ∀ i j, g i j ≠ 0 → H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ

variable {H μ}

theorem polynomial_condition_mul {g h : transform_compatible N R} (hg : is_admissible_transform H μ g) (hh : is_admissible_transform H μ h) : is_admissible_transform H μ (g * h) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [hg i k (left_ne_zero_of_mul hk), hh k j (right_ne_zero_of_mul hk)]

theorem filtered_matrices_add {g h : transform_compatible N R} (hg : is_admissible_transform H μ g) (hh : is_admissible_transform H μ h) : is_admissible_transform H μ (g + h) := by
  intro i j hij
  by_cases hgij : g i j = 0
  · exact hh i j (by simpa [hgij] using hij)
  · exact hg i j hgij

theorem filtered_matrices_smul (a : R) {g : transform_compatible N R} (hg : is_admissible_transform H μ g) : is_admissible_transform H μ (a • g) := by
  intro i j hij
  exact hg i j (right_ne_zero_of_mul (by simpa using hij))

theorem diagonal_is_filtered (d : Fin N → R) : is_admissible_transform H μ (diagonal d) := by
  intro i j hij
  by_cases e : i = j
  · rw [e]
  · exact absurd (diagonal_apply_ne d e) hij

theorem identity_is_filtered : is_admissible_transform H μ (1 : transform_compatible N R) := by
  rw [← diagonal_one]; exact diagonal_is_filtered _

theorem adjoint_basis_eq_structure_matrix (L : IntegralLieBracket N) (i : Fin N) :
    ad L R (Pi.single i 1) = (L.c i).map (Int.cast : ℤ → R) := by
  simp [ad, Pi.single_apply, ite_smul, Finset.sum_ite_eq']

theorem ad_preserves_orthogonal_weight (i : Fin N) (hi : H.wt i ⬝ᵥ μ = 0) : is_admissible_transform H μ (ad H.L R (Pi.single i 1)) := by
  intro k j hkj
  rw [adjoint_basis_eq_structure_matrix, Matrix.map_apply] at hkj
  have hc : H.L.c i k j ≠ 0 := fun h0 => hkj (by rw [h0, Int.cast_zero])
  rw [H.transfer_invariant_valuation_predicate i j k hc, add_dotProduct, hi, zero_add]

variable (H μ R) in
def weight_preserving_submonoid : Submonoid (transform_compatible N R) where
  carrier := {g | is_admissible_transform H μ g}
  one_mem' := identity_is_filtered
  mul_mem' := polynomial_condition_mul

theorem growth_group_le_weight_stabilizer (Λ : growth_subalgebra.IntegralLieBracketBasis l) (A : Subring R) (hΛ : ∀ v ∈ Λ, v ⬝ᵥ μ = 0) :
    growth_subalgebra.G H Λ A ≤ weight_preserving_submonoid H R μ := by
  unfold growth_subalgebra.G growth_subalgebra.T growth_subalgebra.U
  refine sup_le (Submonoid.closure_le.mpr ?_) (Submonoid.closure_le.mpr ?_)
  · rintro g ⟨ν, u, -, -, rfl⟩
    unfold multivariate_polynomial_analytic_hypothesis.WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic
    exact diagonal_is_filtered _
  · rintro g ⟨i, -, h_arg_8230, a, -, rfl⟩
    have h0 := ad_preserves_orthogonal_weight (R := R) i (hΛ _ h_arg_8230)
    unfold growth_subalgebra.x
    exact filtered_matrices_add (filtered_matrices_add identity_is_filtered (filtered_matrices_smul _ h0)) (filtered_matrices_smul _ (show is_admissible_transform H μ (ad H.L R (Pi.single i 1) ^ 2) by rw [pow_two]; exact polynomial_condition_mul h0 h0))

theorem growth_group_mono {Λ Λ' : growth_subalgebra.IntegralLieBracketBasis l} (h : Λ ≤ Λ') (A : Subring R) : growth_subalgebra.G H Λ A ≤ growth_subalgebra.G H Λ' A := by
  unfold growth_subalgebra.G growth_subalgebra.U
  refine sup_le_sup_left (Submonoid.closure_mono ?_) _
  rintro g ⟨i, h1, h2, com_108⟩
  exact ⟨i, h1, h h2, com_108⟩

theorem mem_group_and_weight_eq (A : Subring R) (g : transform_compatible N R) (hg : g ∈ growth_subalgebra.G H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) A) :
    g ∈ growth_subalgebra.G H ⊤ A ∧ ∀ i j, g i j ≠ 0 → H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ := by
  refine ⟨growth_group_mono le_top A hg, growth_group_le_weight_stabilizer (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) A ?_ hg⟩
  intro v wed_100
  have := (AddSubgroup.mem_inf.mp wed_100).2
  simpa using this
end

section
theorem linear_substitution_eval {N : ℕ} {k : Type} [CommRing k] (g : transform_compatible N k) (Q : MvPolynomial (Fin N) ℤ) (y : Fin N → k) :
    MvPolynomial.eval y (exists_subst_hom_preserving_constant (Int.castRingHom k) g Q) = MvPolynomial.aeval (g *ᵥ y) Q := by
  unfold exists_subst_hom_preserving_constant
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
  congr 1
  · exact Subsingleton.elim _ _
  · funext i
    simp [mulVec, dotProduct, Matrix.map_apply, map_sum]

theorem polynomial_invariant_iff_eval {N : ℕ} {k : Type} [Field k] [Infinite k] (g : transform_compatible N k) (Q : MvPolynomial (Fin N) ℤ) :
    exists_subst_hom_preserving_constant (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q ↔
      ∀ y, MvPolynomial.aeval (g *ᵥ y) Q = MvPolynomial.aeval y Q := by
  have hm : ∀ y, MvPolynomial.eval y (MvPolynomial.map (Int.castRingHom k) Q) = MvPolynomial.aeval y Q := by
    intro y; rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]; congr 1
  constructor
  · intro h y
    rw [← linear_substitution_eval, h, hm]
  · intro h
    apply MvPolynomial.funext
    intro y
    rw [linear_substitution_eval, hm, h]

theorem affine_relation_system_mono {c c' : ℕ} (h : c ≤ c') {R : Type} [CommRing R] {A : Subring R} (hc : growth_subalgebra.AffineRelationSystem c' A) : growth_subalgebra.AffineRelationSystem c A := by
  obtain ⟨b, hb, e⟩ := hc
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  refine ⟨b * m, A.mul_mem hb (natCast_mem A m), ?_⟩
  rw [hm, Nat.cast_mul] at e
  rw [← e]; ring

theorem affine_relations_of_infinite_field (hR : growth_subalgebra.siegel_family_number_field_valuation_condition) (hI : growth_subalgebra.integral_form_condition) {N l : ℕ} (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis N l) (hs : growth_subalgebra.Std H) :
    ∃ (c : ℕ) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)), ∀ (k : Type) [Field k] [Infinite k], growth_subalgebra.AffineRelationSystem c (⊤ : Subring k) →
      ∀ g ∈ growth_subalgebra.G H ⊤ (⊤ : Subring k), Lie.ProductFieldAutomorphism H.L g ∧
        ∀ Q ∈ 𝒬, exists_subst_hom_preserving_constant (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q := by
  obtain ⟨c1, -, hc1⟩ := hR N l H hs
  obtain ⟨c2, -, nor_101⟩ := hI N l H hs
  obtain ⟨𝒬, coordinate_pairing⟩ := nor_101 ⊤
  refine ⟨max c1 c2, 𝒬, fun k _ _ h_loc_2816 g hg => ?_⟩
  obtain ⟨hKG, hG, -⟩ := hc1 ⊤ k ⊤ (affine_relation_system_mono (le_max_left _ _) h_loc_2816)
  refine ⟨(hG g hg).1, fun Q hQ => (polynomial_invariant_iff_eval g Q).mpr fun y => ?_⟩
  exact (coordinate_pairing k (affine_relation_system_mono (le_max_right _ _) h_loc_2816)).1 Q hQ g (hKG ▸ hg) y
end

section
variable {N l : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis N l} {R : Type} [CommRing R] {μ : Fin l → ℤ}

variable (H μ) in
def strictly_raises_weight (X : transform_compatible N R) : Prop := ∀ i j, X i j ≠ 0 → H.wt j ⬝ᵥ μ < H.wt i ⬝ᵥ μ

theorem zero_satisfies_weight_condition_1 : strictly_raises_weight H μ (0 : transform_compatible N R) := fun _ _ h => absurd rfl h

theorem polynomial_condition_add {X Y : transform_compatible N R} (hX : strictly_raises_weight H μ X) (hY : strictly_raises_weight H μ Y) : strictly_raises_weight H μ (X + Y) := by
  intro i j hij
  by_cases h : X i j = 0
  · exact hY i j (by simpa [h] using hij)
  · exact hX i j h

theorem matrix_space_smul (a : R) {X : transform_compatible N R} (hX : strictly_raises_weight H μ X) : strictly_raises_weight H μ (a • X) :=
  fun i j hij => hX i j (right_ne_zero_of_mul (by simpa using hij))

theorem matrix_space_mul {X Y : transform_compatible N R} (hX : strictly_raises_weight H μ X) (hY : strictly_raises_weight H μ Y) : strictly_raises_weight H μ (X * Y) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  exact (hY k j (right_ne_zero_of_mul hk)).trans (hX i k (left_ne_zero_of_mul hk))

theorem filtered_mul_left {g X : transform_compatible N R} (hg : is_admissible_transform H μ g) (hX : strictly_raises_weight H μ X) : strictly_raises_weight H μ (g * X) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [hg i k (left_ne_zero_of_mul hk)]; exact hX k j (right_ne_zero_of_mul hk)

theorem filtered_mul_right {g X : transform_compatible N R} (hX : strictly_raises_weight H μ X) (hg : is_admissible_transform H μ g) : strictly_raises_weight H μ (X * g) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [← hg k j (right_ne_zero_of_mul hk)]; exact hX i k (left_ne_zero_of_mul hk)

theorem ad_basis_weight_condition (i : Fin N) (hi : 0 < H.wt i ⬝ᵥ μ) : strictly_raises_weight H μ (ad H.L R (Pi.single i 1)) := by
  intro k j hkj
  rw [adjoint_basis_eq_structure_matrix, Matrix.map_apply] at hkj
  have hc : H.L.c i k j ≠ 0 := fun h0 => hkj (by rw [h0, Int.cast_zero])
  rw [H.transfer_invariant_valuation_predicate i j k hc, add_dotProduct]; linarith

theorem polynomial_condition_sub_one (A : Subring R) (Λ : growth_subalgebra.IntegralLieBracketBasis l) (ν : Fin l → ℤ) (u : transform_compatible N R) (hu : u ∈ growth_subalgebra.bounded_lattice_pairs_of_mem H Λ A ν) :
    strictly_raises_weight H ν (u - 1) := by
  unfold growth_subalgebra.bounded_lattice_pairs_of_mem growth_subalgebra.U at hu
  induction hu using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, -, ⟨-, hpos⟩, a, -, rfl⟩ := hx
    have h0 := ad_basis_weight_condition (R := R) (μ := ν) (H := H) i hpos
    unfold growth_subalgebra.x
    rw [show ∀ (X : transform_compatible N R) (b : R), 1 + a • X + b • X ^ 2 - 1 = a • X + b • (X * X) from
      fun X b => by rw [pow_two]; abel]
    exact polynomial_condition_add (matrix_space_smul _ h0) (matrix_space_smul _ (matrix_space_mul h0 h0))
  | one => simpa using (zero_satisfies_weight_condition_1 : strictly_raises_weight H ν (0 : transform_compatible N R))
  | mul x y _ _ hx hy =>
    rw [show x * y - 1 = (x - 1) + (y - 1) + (x - 1) * (y - 1) by noncomm_ring]
    exact polynomial_condition_add (polynomial_condition_add hx hy) (matrix_space_mul hx hy)

theorem exists_filtered_matrix_lift (hx : ∀ i, H.wt i ≠ 0 → ∀ a b : R, growth_subalgebra.x H i a * growth_subalgebra.x H i b = growth_subalgebra.x H i (a + b))
    (A : Subring R) (Λ : growth_subalgebra.IntegralLieBracketBasis l) (ν : Fin l → ℤ) (u : transform_compatible N R) (hu : u ∈ growth_subalgebra.bounded_lattice_pairs_of_mem H Λ A ν) :
    ∃ v ∈ growth_subalgebra.bounded_lattice_pairs_of_mem H Λ A ν, v * u = 1 := by
  unfold growth_subalgebra.bounded_lattice_pairs_of_mem growth_subalgebra.U at hu ⊢
  induction hu using Submonoid.closure_induction with
  | mem x hx' =>
    obtain ⟨i, hi, hΨ, a, ha, rfl⟩ := hx'
    refine ⟨growth_subalgebra.x H i (-a), Submonoid.subset_closure ⟨i, hi, hΨ, -a, A.neg_mem ha, rfl⟩, ?_⟩
    rw [hx i hi, neg_add_cancel]
    simp [growth_subalgebra.x]
  | one => exact ⟨1, one_mem _, one_mul 1⟩
  | mul x y _ _ hx hy =>
    obtain ⟨v1, hv1, e1⟩ := hx
    obtain ⟨v2, polynomial_span_condition_holds, e2⟩ := hy
    exact ⟨v2 * v1, mul_mem polynomial_span_condition_holds hv1, by rw [mul_assoc, ← mul_assoc v1, e1, one_mul, e2]⟩

theorem is_unit_lead_of_det_unit (ν : Fin l → ℤ) (g : transform_compatible N R) (hg : is_admissible_transform H ν g) (hu : IsUnit g.det) :
    IsUnit (growth_subalgebra.lead H ν g) := by
  classical
  have e := Matrix.twoBlockTriangular_det g (fun i => 0 ≤ H.wt i ⬝ᵥ ν) (fun i hi j hj => by
    by_contra h
    exact hi (hg i j h ▸ hj))
  rw [e] at hu
  exact isUnit_of_mul_isUnit_left hu

theorem growth_group_weight_decomposition (hR : growth_subalgebra.siegel_family_number_field_valuation_condition) (hB : growth_subalgebra.eventual_linear_change_height_criterion) (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis N l) (hs : growth_subalgebra.Std H) :
    ∃ c : ℕ, ∀ (k : Type) [Field k], growth_subalgebra.AffineRelationSystem c (⊤ : Subring k) → ∀ (μ : Fin l → ℤ) (g : transform_compatible N k),
      g ∈ growth_subalgebra.G H ⊤ (⊤ : Subring k) → is_admissible_transform H μ g → g ∈ growth_subalgebra.G H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) (⊤ : Subring k) := by
  obtain ⟨c1, -, hc1⟩ := hR N l H hs
  obtain ⟨c2, -, nor_101⟩ := hB N l H hs
  refine ⟨max c1 c2, fun k _ h_loc_2816 μ g hg hgr => ?_⟩
  have differential_height_data_of_coordinates_1 := affine_relation_system_mono (le_max_left _ _) h_loc_2816
  have h_loc_23382 := affine_relation_system_mono (le_max_right _ _) h_loc_2816
  obtain ⟨-, continuous_matrix_eq, hx1⟩ := hc1 ⊤ k ⊤ differential_height_data_of_coordinates_1
  obtain ⟨-, h_loc_3456, -⟩ := hc1 (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) k ⊤ differential_height_data_of_coordinates_1
  obtain ⟨h_loc_19237, -, g', -, hgg'⟩ := continuous_matrix_eq g hg
  have dif_105 : IsUnit g.det := by
    have := congrArg Matrix.det hgg'
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  obtain ⟨u, hu, u', hu', m, hm, h_loc_14390⟩ := (nor_101 ⊤ k h_loc_23382 μ g h_loc_19237).2 inferInstance hg (is_unit_lead_of_det_unit μ g hgr dif_105)
  have hx : ∀ i, H.wt i ≠ 0 → ∀ a b : k, growth_subalgebra.x H i a * growth_subalgebra.x H i b = growth_subalgebra.x H i (a + b) := fun i hi => (hx1 i hi).1
  obtain ⟨v, wed_100, h_loc_10463⟩ := exists_filtered_matrix_lift hx ⊤ ⊤ μ u' hu'
  have hu'v : u' * v = 1 := mul_eq_one_comm.mp h_loc_10463
  obtain ⟨-, -, m', hm', hmm'⟩ := h_loc_3456 m hm
  have h_loc_17449 : m' * m = 1 := mul_eq_one_comm.mp hmm'
  have h_loc_3730 : is_admissible_transform H μ m' := (mem_group_and_weight_eq ⊤ m' hm').2
  have h_loc_14659 : strictly_raises_weight H (-μ) (u - 1) := polynomial_condition_sub_one ⊤ ⊤ (-μ) u hu
  have h_mem_1051 : strictly_raises_weight H μ (v - 1) := polynomial_condition_sub_one ⊤ ⊤ μ v wed_100
  have h_loc_24123 : u = g * v * m' := by
    calc u = u * m * (u' * v) * m' := by rw [hu'v, mul_one, mul_assoc, hmm', mul_one]
      _ = g * v * m' := by rw [h_loc_14390]; simp only [mul_assoc]
  have h_loc_14282 : strictly_raises_weight H μ (g * (v - 1) * m') := filtered_mul_right (filtered_mul_left hgr h_mem_1051) h_loc_3730
  have e : u = g * m' + g * (v - 1) * m' := by rw [h_loc_24123]; noncomm_ring
  have hg' : is_admissible_transform H μ (g * m') := polynomial_condition_mul hgr h_loc_3730
  have key : g * m' = 1 := by
    ext i j
    by_cases hd : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ
    · have h1 : (u - 1) i j = 0 := by
        by_contra h
        have := h_loc_14659 i j h
        simp only [dotProduct_neg] at this
        linarith
      have h2 : (g * (v - 1) * m') i j = 0 := by
        by_contra h
        have := h_loc_14282 i j h
        linarith
      have h3 := congrFun (congrFun e i) j
      rw [Matrix.add_apply] at h3
      rw [Matrix.sub_apply, sub_eq_zero] at h1
      rw [h1, h2, add_zero] at h3
      exact h3.symm
    · have h3 : (g * m') i j = 0 := by
        by_contra h
        exact hd (hg' i j h)
      rw [h3, Matrix.one_apply_ne (fun e => hd (by rw [e]))]
  have : g = m := by rw [← one_mul m, ← key, mul_assoc, h_loc_17449, mul_one]
  rw [this]; exact hm
end

def lie_automorphism_mem_of_fixed_coordinates : Prop := ∀ N l (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis N l), growth_subalgebra.Std H → ∃ c : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k],
  growth_subalgebra.AffineRelationSystem c (⊤ : Subring k) → ∀ ψ : transform_compatible N k, Lie.ProductFieldAutomorphism H.L ψ → (∀ y, growth_subalgebra.LocalProjectiveCoordinates H y → ψ *ᵥ y = y) → ψ ∈ growth_subalgebra.G H ⊤ ⊤

section
variable {N l : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis N l}

theorem product_field_automorphism_mul {R : Type} [CommRing R] {g h : transform_compatible N R} (hg : Lie.ProductFieldAutomorphism H.L g) (hh : Lie.ProductFieldAutomorphism H.L h) :
    Lie.ProductFieldAutomorphism H.L (g * h) := by
  refine ⟨hg.1.mul hh.1, fun x => ?_⟩
  rw [mul_assoc, hh.2 x, ← mul_assoc, hg.2 (h *ᵥ x), mulVec_mulVec, mul_assoc]

theorem weight_eq_zero_of_sum_eq_zero (hs : growth_subalgebra.Std H) (i : Fin N) (h : H.wt i ⬝ᵥ 1 = 0) : H.wt i = 0 := by
  have hsum : ∑ k, H.wt i k = 0 := by simpa [dotProduct] using h
  rcases hs.base.2 i with hp | hn
  · funext k
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hp k)).mp hsum k (Finset.mem_univ k)
  · funext k
    have := (Finset.sum_eq_zero_iff_of_nonpos (fun k _ => hn k)).mp hsum k (Finset.mem_univ k)
    simpa using this

theorem local_projective_mul_vec (hs : growth_subalgebra.Std H) {R : Type} [CommRing R] (φ : transform_compatible N R)
    (hφ : ∀ i j, φ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1) (y : complex_coordinate_condition N R) (hy : growth_subalgebra.LocalProjectiveCoordinates H y) : growth_subalgebra.LocalProjectiveCoordinates H (φ *ᵥ y) := by
  intro i hi
  simp only [mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h_loc_23498 : y j = 0
  · rw [h_loc_23498, mul_zero]
  · have h_loc_4901 : H.wt j = 0 := by by_contra h; exact h_loc_23498 (hy j h)
    by_cases h_arg_10556 : φ i j = 0
    · rw [h_arg_10556, zero_mul]
    · exact absurd (weight_eq_zero_of_sum_eq_zero hs i     (by rw [hφ i j h_arg_10556, h_loc_4901, zero_dotProduct])) hi

theorem mul_vec_eq_self_of_local_projective {R : Type} [CommRing R] (A : Subring R) (t : transform_compatible N R) (ht : t ∈ growth_subalgebra.T H A) (y : complex_coordinate_condition N R)
    (hy : growth_subalgebra.LocalProjectiveCoordinates H y) : t *ᵥ y = y := by
  unfold growth_subalgebra.T at ht
  induction ht using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨ν, u, -, -, rfl⟩ := hx
    funext i
    unfold multivariate_polynomial_analytic_hypothesis.WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic
    rw [mulVec_diagonal]
    by_cases hi : H.wt i = 0
    · rw [hi, zero_dotProduct, zpow_zero, Units.val_one, one_mul]
    · rw [hy i hi, mul_zero]
  | one => exact one_mulVec y
  | mul x x' _ _ hx hx' => rw [← mulVec_mulVec, hx', hx]

theorem finite_defining_polynomials_exist (hR : growth_subalgebra.siegel_family_number_field_valuation_condition) (hA : growth_subalgebra.zilber_pink_height_bound_13) (hI : growth_subalgebra.integral_form_condition) (h_subset_119 : growth_subalgebra.valuative_polynomial_hypothesis) (hF : lie_automorphism_mem_of_fixed_coordinates)
    (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis N l) (hs : growth_subalgebra.Std H) : ∃ (c : ℕ) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)),
      ∀ (k : Type) [Field k] [IsAlgClosed k], growth_subalgebra.AffineRelationSystem c (⊤ : Subring k) → ∀ g : transform_compatible N k,
        (g ∈ growth_subalgebra.G H ⊤ ⊤ ↔ Lie.ProductFieldAutomorphism H.L g ∧ ∀ Q ∈ 𝒬, exists_subst_hom_preserving_constant (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q) := by
  classical
  obtain ⟨c1, -, hc1⟩ := hR N l H hs
  obtain ⟨c2, -, nor_101⟩ := hA N l H hs
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, hc3⟩ := hI N l H hs
  obtain ⟨integer_ring_criterion_of_saturation, -, hlo_110⟩ := h_subset_119 N l H hs
  obtain ⟨curve_point_bound_of_auxiliary_bounds, h_loc_9592⟩ := hF N l H hs
  obtain ⟨𝒟, h_arg_2865, h_loc_11149⟩ := nor_101 ⊤
  obtain ⟨𝒬, coordinate_pairing⟩ := hc3 ⊤
  refine ⟨max (max (max c1 c2) (max curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation)) curve_point_bound_of_auxiliary_bounds, 𝒬, fun k _ _ h_loc_2816 g => ?_⟩
  have differential_height_data_of_coordinates_1 : growth_subalgebra.AffineRelationSystem c1 (⊤ : Subring k) := affine_relation_system_mono (by omega) h_loc_2816
  have h_loc_23382 : growth_subalgebra.AffineRelationSystem c2 (⊤ : Subring k) := affine_relation_system_mono (by omega) h_loc_2816
  have h_loc_21748 : growth_subalgebra.AffineRelationSystem curve_point_vanishing_of_fiber_hypotheses (⊤ : Subring k) := affine_relation_system_mono (by omega) h_loc_2816
  have h_loc_12565 : growth_subalgebra.AffineRelationSystem integer_ring_criterion_of_saturation (⊤ : Subring k) := affine_relation_system_mono (by omega) h_loc_2816
  have ad_quintic_annihilates : growth_subalgebra.AffineRelationSystem curve_point_bound_of_auxiliary_bounds (⊤ : Subring k) := affine_relation_system_mono (by omega) h_loc_2816
  obtain ⟨hKG, hG, -⟩ := hc1 ⊤ k ⊤ differential_height_data_of_coordinates_1
  obtain ⟨h_ne_zero_467, h_loc_7919⟩ := coordinate_pairing k h_loc_21748
  have h_loc_4582 : ∀ h ∈ growth_subalgebra.G H ⊤ (⊤ : Subring k), ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (h *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun h hh Q hQ y => h_ne_zero_467 Q hQ h (hKG ▸ hh) y
  constructor
  · intro hg
    exact ⟨(hG g hg).1, fun Q hQ => (polynomial_invariant_iff_eval g Q).mpr (h_loc_4582 g hg Q hQ)⟩
  rintro ⟨h_loc_19237, hQ⟩
  have hQ' : ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (g *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun Q h => (polynomial_invariant_iff_eval g Q).mp (hQ Q h)
  obtain ⟨δ, ⟨hδ, transfer_of_algebraic_independent_images, h_le_515, e⟩, -⟩ := (h_loc_11149 k h_loc_23382 g).mp h_loc_19237
  rw [hKG] at h_le_515
  obtain ⟨-, -, h_loc_11404, hkk', h_arg_9090⟩ := hG transfer_of_algebraic_independent_images h_le_515
  have h_le_1461 : h_loc_11404 * transfer_of_algebraic_independent_images = 1 := mul_eq_one_comm.mp h_arg_9090
  set φ := g * h_loc_11404 with hφ
  have hφg : φ * transfer_of_algebraic_independent_images = g := by rw [hφ, mul_assoc, h_le_1461, mul_one]
  have h_loc_21677 : Lie.ProductFieldAutomorphism H.L φ := product_field_automorphism_mul h_loc_19237 (hG h_loc_11404 hkk').1
  have h_loc_24882 : ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (φ *ᵥ y) Q = MvPolynomial.aeval y Q := by
    intro Q h_monic_31 y
    rw [hφ, ← mulVec_mulVec, hQ' Q h_monic_31, h_loc_4582 h_loc_11404 hkk' Q h_monic_31]
  obtain ⟨b, -, hb⟩ := h_loc_23382
  have h_ne_zero_1024 : φ = b • δ.map (Int.cast : ℤ → k) := by
    have : (c2.factorial : k) • φ = δ.map (Int.cast : ℤ → k) := by
      rw [hφ, ← smul_mul_assoc, e, mul_assoc, h_arg_9090, mul_one]
    rw [← this, smul_smul, hb, one_smul]
  have h_ne_zero_888 : ∀ i j, φ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1 := by
    intro i j hij
    rw [h_ne_zero_1024] at hij
    refine h_arg_2865 δ hδ i j fun h0 => hij ?_
    simp [h0]
  obtain ⟨𝒩, -, h_arg_1077, h_arg_9084⟩ := (hlo_110 ⊤ k h_loc_12565).2.2
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ y, growth_subalgebra.LocalProjectiveCoordinates H y → ∃ w ∈ 𝒩, φ *ᵥ y = w *ᵥ y := by
    intro y hy
    obtain ⟨w, h_le_5601, hw⟩ := h_loc_7919 y (φ *ᵥ y) hy (local_projective_mul_vec hs φ h_ne_zero_888 y hy) fun P hP => (h_loc_24882 P hP y).symm
    obtain ⟨w₀, hw₀, t, ht, rfl⟩ := h_arg_9084 w h_le_5601
    exact ⟨w₀, hw₀, by rw [hw, ← mulVec_mulVec, mul_vec_eq_self_of_local_projective ⊤ t ht y hy]⟩
  set P : transform_compatible N k := diagonal fun i => if H.wt i = 0 then 1 else 0 with hP
  have hPc : ∀ x, growth_subalgebra.LocalProjectiveCoordinates H (P *ᵥ x) := by
    intro x i hi; rw [hP, mulVec_diagonal, if_neg hi, zero_mul]
  have h_loc_15097 : ∀ y, growth_subalgebra.LocalProjectiveCoordinates H y → P *ᵥ y = y := by
    intro y hy; funext i; rw [hP, mulVec_diagonal]
    by_cases hi : H.wt i = 0
    · rw [if_pos hi, one_mul]
    · rw [if_neg hi, zero_mul, hy i hi]
  obtain ⟨w₀, hw₀, h_arg_12996⟩ : ∃ w ∈ 𝒩, ∀ y, growth_subalgebra.LocalProjectiveCoordinates H y → φ *ᵥ y = w *ᵥ y := by
    by_contra eva_108
    push_neg at eva_108
    have hne' : ∀ w : 𝒩, LinearMap.ker (Matrix.toLin' ((φ - w.1) * P)) ≠ ⊤ := by
      intro w htop
      obtain ⟨y, hy, h_loc_21860⟩ := eva_108 w.1 w.2
      apply h_loc_21860
      have : ((φ - w.1) * P) *ᵥ y = 0 := by
        have := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top : y ∈ LinearMap.ker (Matrix.toLin' ((φ - w.1) * P)))
        simpa [sub_mul, sub_mulVec] using this
      rw [← mulVec_mulVec, h_loc_15097 y hy, sub_mulVec, sub_eq_zero] at this
      exact this
    obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ hne'
    obtain ⟨w, hw, hwe⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings (P *ᵥ x) (hPc x)
    apply hx ⟨w, hw⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, ← mulVec_mulVec, sub_mulVec, hwe, sub_self]
  have h_mem_1288 : w₀ ∈ growth_subalgebra.G H ⊤ (⊤ : Subring k) := (h_arg_1077 hw₀).1
  obtain ⟨h_arg_1809, -, w₀', h_arg_8470, h_arg_2771⟩ := hG w₀ h_mem_1288
  have h_loc_9317 : w₀' * w₀ = 1 := mul_eq_one_comm.mp h_arg_2771
  have hψ : w₀' * φ ∈ growth_subalgebra.G H ⊤ (⊤ : Subring k) := by
    refine h_loc_9592 k ad_quintic_annihilates (w₀' * φ) (product_field_automorphism_mul (hG w₀' h_arg_8470).1 h_loc_21677) fun y hy => ?_
    rw [← mulVec_mulVec, h_arg_12996 y hy, mulVec_mulVec, h_loc_9317, one_mulVec]
  have : g = w₀ * (w₀' * φ) * transfer_of_algebraic_independent_images := by rw [← mul_assoc, h_arg_2771, one_mul, hφg]
  rw [this]
  exact mul_mem (mul_mem h_mem_1288 hψ) h_le_515
end

section
variable {N l : ℕ}

theorem eval_aeval_polynomial_family (Q : MvPolynomial (Fin N) ℤ) (v : Fin N → Polynomial ℂ) (t : ℂ) :
    (MvPolynomial.aeval v Q).eval t = MvPolynomial.aeval (fun i => (v i).eval t) Q := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, ← Polynomial.coe_evalRingHom, MvPolynomial.eval₂_comp_left]
  congr 1
  exact Subsingleton.elim _ _

theorem nilpotent_adjoint_analytic_criterion (hR : growth_subalgebra.siegel_family_number_field_valuation_condition) (hA : growth_subalgebra.zilber_pink_height_bound_13) (hI : growth_subalgebra.integral_form_condition) (h_subset_119 : growth_subalgebra.valuative_polynomial_hypothesis) (hF : lie_automorphism_mem_of_fixed_coordinates)
    (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis N l) (hs : growth_subalgebra.Std H) : ∀ Z : complex_coordinate_condition N ℂ, ad H.L ℂ Z ^ 3 = 0 → Lie.analytic_matrix_criterion H.L Z ∈ growth_subalgebra.G H ⊤ ⊤ := by
  classical
  obtain ⟨c, 𝒬, hsep⟩ := finite_defining_polynomials_exist hR hA hI h_subset_119 hF H hs
  obtain ⟨S, hS⟩ := group_factorization_exists hR hA H hs
  intro Z int_109
  have hiff := hsep ℂ (affine_relation_top_subring c)
  refine (hiff _).mpr ⟨cubic_nilpotent_gives_automorphism H.L Z int_109, fun Q hQ => (polynomial_invariant_iff_eval _ Q).mpr fun y => ?_⟩
  have h_loc_4582 : ∀ h ∈ growth_subalgebra.G H ⊤ (⊤ : Subring ℂ), ∀ y, MvPolynomial.aeval (h *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun h hh y => (polynomial_invariant_iff_eval h Q).mp (((hiff h).mp hh).2 Q hQ) y
  set D := ad H.L ℂ Z with hD
  set v : Fin N → Polynomial ℂ := fun i => Polynomial.C (y i) + Polynomial.X * Polynomial.C ((D *ᵥ y) i) +
    Polynomial.X ^ 2 * Polynomial.C ((2:ℂ)⁻¹ * ((D * D) *ᵥ y) i) with wed_100
  set F := MvPolynomial.aeval v Q with h_loc_13165
  have exi_115 : ∀ t : ℂ, F.eval t = MvPolynomial.aeval (Lie.analytic_matrix_criterion H.L (t • Z) *ᵥ y) Q := by
    intro t
    rw [h_loc_13165, eval_aeval_polynomial_family]
    refine congrArg (fun w => MvPolynomial.aeval w Q) (funext fun i => ?_)
    simp only [wed_100, Lie.analytic_matrix_criterion, ad_smul_6, smul_pow, add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, pow_two, smul_smul, smul_mul_assoc, mul_smul_comm, ← hD]
    ring
  have com_102 : ∀ t : ℂ, F.eval t ∈ S.image fun δ => MvPolynomial.aeval (intermediate_field_of_polynomial_hypotheses δ *ᵥ y) Q := by
    intro t
    have h_loc_19237 : Lie.ProductFieldAutomorphism H.L (Lie.analytic_matrix_criterion H.L (t • Z)) :=
      cubic_nilpotent_gives_automorphism H.L (t • Z) (by rw [ad_smul_6, smul_pow, int_109, smul_zero])
    obtain ⟨δ, hδ, transfer_of_algebraic_independent_images, h_le_515, e⟩ := hS _ h_loc_19237
    rw [exi_115, e, ← mulVec_mulVec, h_loc_4582 transfer_of_algebraic_independent_images h_le_515]
    exact Finset.mem_image_of_mem _ hδ
  have height_bound_prod : ∏ s ∈ S.image (fun δ => MvPolynomial.aeval (intermediate_field_of_polynomial_hypotheses δ *ᵥ y) Q), (F - Polynomial.C s) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    convert Set.infinite_univ (α := ℂ)
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, Polynomial.IsRoot, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_C]
    exact Finset.prod_eq_zero (com_102 t) (sub_self _)
  obtain ⟨s, -, hs0⟩ := Finset.prod_eq_zero_iff.mp height_bound_prod
  have hFc : F = Polynomial.C s := sub_eq_zero.mp hs0
  have h1 := exi_115 1
  have h0 := exi_115 0
  rw [one_smul] at h1
  have e0 : Lie.analytic_matrix_criterion H.L ((0 : ℂ) • Z) = 1 := by
    simp [Lie.analytic_matrix_criterion, ad_zero_4]
  rw [e0, one_mulVec] at h0
  rw [← h1, ← h0, hFc, Polynomial.eval_C, Polynomial.eval_C]

theorem analytic_differential_criterion_of_valuation (hR : growth_subalgebra.siegel_family_number_field_valuation_condition) (hB : growth_subalgebra.eventual_linear_change_height_criterion) (h_subset_119 : growth_subalgebra.valuative_polynomial_hypothesis) (hA : growth_subalgebra.zilber_pink_height_bound_13) (hI : growth_subalgebra.integral_form_condition) (hF : lie_automorphism_mem_of_fixed_coordinates) :
    analytic_differential_condition_21 := by
  intro N l H hs
  obtain ⟨c, 𝒬, hsep⟩ := finite_defining_polynomials_exist hR hA hI h_subset_119 hF H hs
  obtain ⟨c', h_loc_1296⟩ := growth_group_weight_decomposition hR hB H hs
  obtain ⟨S, hS⟩ := group_factorization_exists hR hA H hs
  refine ⟨𝒬, ⟨max c c', fun k _ _ h_loc_2816 g => ⟨hsep k (affine_relation_system_mono (le_max_left _ _) h_loc_2816) g, fun μ =>
    ⟨fun h => mem_group_and_weight_eq ⊤ g h, fun h => h_loc_1296 k (affine_relation_system_mono (le_max_right _ _) h_loc_2816) μ g h.1 h.2⟩⟩⟩,
    ⟨S, hS⟩, nilpotent_adjoint_analytic_criterion hR hA hI h_subset_119 hF H hs⟩
end

end finite_scale_index.valuation_matrix_subring
