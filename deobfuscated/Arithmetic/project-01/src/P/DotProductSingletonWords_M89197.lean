import P.ResidueMatrixCondition_M90018

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.normalized_place_data
open Matrix
open Fintype (card)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

section form
variable {R : Type} [CommRing R]
def finite_closure_of_mul_sub_mul (E a b : Matrix ι ι R) : R := E.det * (a * E.adjugate * bᵀ * E).trace
theorem pairing_add_smul_left (E x y z : Matrix ι ι R) (n : ℕ) : finite_closure_of_mul_sub_mul E (x + n • y) z = finite_closure_of_mul_sub_mul E x z + n * finite_closure_of_mul_sub_mul E y z := by
  simp only [finite_closure_of_mul_sub_mul, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul]
  rw [nsmul_eq_mul]; ring
theorem pairing_add_smul_right_1 (E x y z : Matrix ι ι R) (n : ℕ) : finite_closure_of_mul_sub_mul E z (x + n • y) = finite_closure_of_mul_sub_mul E z x + n * finite_closure_of_mul_sub_mul E z y := by
  simp only [finite_closure_of_mul_sub_mul, transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add, trace_smul]
  rw [nsmul_eq_mul]; ring
theorem trace_mul_eq_sum (a : Matrix ι ι ℤ) : ((a.trace : ℤ) : R) = (local_parameter R a).trace := AddMonoidHom.map_trace (Int.castRingHom R) a
theorem local_parameter_cross_product_bound (E a b : Matrix ι ι ℤ) : ((finite_closure_of_mul_sub_mul E a b : ℤ) : R) = finite_closure_of_mul_sub_mul (local_parameter R E) (local_parameter R a) (local_parameter R b) := by
  have e : local_parameter R E.adjugate = (local_parameter R E).adjugate := (Int.castRingHom R).map_adjugate E
  have d : ((E.det : ℤ) : R) = (local_parameter R E).det := (Int.castRingHom R).map_det E
  rw [finite_closure_of_mul_sub_mul, Int.cast_mul, d, trace_mul_eq_sum, local_parameter_mul, local_parameter_mul, local_parameter_mul, e]
  rfl
theorem pairing_conjugation_invariant {E ρ ρ' : Matrix ι ι R} {χ : R} (h1 : ρ' * ρ = 1) (h2 : ρ * ρ' = 1) (hE : ρᵀ * E * ρ = χ • E) (a b : Matrix ι ι R) :
    finite_closure_of_mul_sub_mul E (ρ * a * ρ') (ρ * b * ρ') = finite_closure_of_mul_sub_mul E a b := by
  have t : ρ'ᵀ * ρᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
  have shifted_commutator_sandwich_eq_zero : χ • (ρ' * E.adjugate * ρ'ᵀ) * E = E.det • 1 := by
    rw [Matrix.smul_mul, ← Matrix.mul_smul, ← hE]
    calc _ = ρ' * (E.adjugate * (ρ'ᵀ * ρᵀ) * E) * ρ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [t, Matrix.mul_one, adjugate_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h1]
  have mul_106 : E.det • χ • (ρ' * E.adjugate * ρ'ᵀ) = E.det • E.adjugate := by
    have := congrArg (· * E.adjugate) shifted_commutator_sandwich_eq_zero
    simp only [Matrix.mul_assoc _ E, mul_adjugate] at this
    rwa [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul] at this
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (ρ * a * ρ' * E.adjugate * (ρ * b * ρ')ᵀ * E).trace = (a * (χ • (ρ' * E.adjugate * ρ'ᵀ)) * bᵀ * E).trace := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_smul, ← hE]
    simp only [transpose_mul, ← Matrix.mul_assoc]
    rw [trace_mul_comm _ ρ]
    simp only [← Matrix.mul_assoc]
  have scaled_product_le_scaled_sq : ∀ X, E.det * (a * X * bᵀ * E).trace = (a * (E.det • X) * bᵀ * E).trace := fun X => by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, smul_eq_mul]
  rw [finite_closure_of_mul_sub_mul, finite_closure_of_mul_sub_mul, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, mul_106, scaled_product_le_scaled_sq]
end form

open scoped MatrixOrder in
theorem pairing_self_pos_of_commute {E j a : Matrix ι ι ℝ} (hQ : (jᵀ * E).PosDef) (c : a * j = j * a) (a0 : a ≠ 0) : 0 < finite_closure_of_mul_sub_mul E a a := by
  obtain ⟨_, ⟨C, rfl⟩, e⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hQ.isStrictlyPositive
  obtain ⟨C, C', h2, h1⟩ := C
  replace e : jᵀ * E = Cᵀ * C := by simpa [star_eq_conjTranspose] using e
  have t : C'ᵀ * Cᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
  have i : C' * C'ᵀ * jᵀ * E = 1 := by
    rw [Matrix.mul_assoc, e, Matrix.mul_assoc, ← Matrix.mul_assoc C'ᵀ, t, Matrix.one_mul, h1]
  have d : E.det ≠ 0 := (isUnit_det_of_left_inverse i).ne_zero
  have ad : E.adjugate = E.det • (C' * C'ᵀ * jᵀ) := by
    rw [← Matrix.one_mul E.adjugate, ← i, Matrix.mul_assoc _ E, mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have c' : jᵀ * aᵀ = aᵀ * jᵀ := by rw [← transpose_mul, c, transpose_mul]
  have k : (a * (C' * C'ᵀ * jᵀ) * aᵀ * E).trace = (C * a * C' * (C * a * C')ᴴ).trace := by
    calc _ = (a * C' * C'ᵀ * (jᵀ * aᵀ) * E).trace := by simp only [Matrix.mul_assoc]
      _ = (a * C' * C'ᵀ * aᵀ * Cᵀ * C).trace := by rw [c']; simp only [Matrix.mul_assoc, e]
      _ = _ := by rw [trace_mul_comm, conjTranspose_eq_transpose_of_trivial]; simp only [transpose_mul, Matrix.mul_assoc]
  have p : 0 < (C * a * C' * (C * a * C')ᴴ).trace := (posSemidef_self_mul_conjTranspose _).trace_nonneg.lt_of_ne' fun z => a0 (by
    have := congrArg (C' * · * C) (trace_mul_conjTranspose_self_eq_zero_iff.1 z)
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul] at this
    rwa [Matrix.mul_assoc, h1, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] at this)
  rw [finite_closure_of_mul_sub_mul, ad, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, k, smul_eq_mul, ← mul_assoc]
  exact mul_pos (mul_self_pos.2 d) p

theorem exists_base_coordinates_of_galois_stable_line {E : Matrix ι ι ℤ} {S : AddSubgroup (Matrix ι ι ℤ)} {CanonicalAnticommutationRelations : Matrix ι ι ℤ → Matrix ι ι ℤ → Prop} (pos : ∀ a ∈ S, a ≠ 0 → 0 < finite_closure_of_mul_sub_mul E a a)
    (ex : ∀ a ∈ S, ∃ b ∈ S, CanonicalAnticommutationRelations a (a + 4 • b)) (inv : ∀ a a' b b', CanonicalAnticommutationRelations a a' → CanonicalAnticommutationRelations b b' → finite_closure_of_mul_sub_mul E a' b' = finite_closure_of_mul_sub_mul E a b) : ∀ a ∈ S, CanonicalAnticommutationRelations a a := by
  have nn : ∀ a ∈ S, 0 ≤ finite_closure_of_mul_sub_mul E a a := fun a m => by
    by_cases z : a = 0
    · simp [z, finite_closure_of_mul_sub_mul]
    · exact (pos a m z).le
  suffices h : ∀ n : ℕ, ∀ a ∈ S, finite_closure_of_mul_sub_mul E a a < n → CanonicalAnticommutationRelations a a from fun a m => h ((finite_closure_of_mul_sub_mul E a a).toNat + 1) a m (by omega)
  intro n
  induction n with
  | zero => exact fun a m h => (h.not_ge (nn a m)).elim
  | succ n ih =>
    intro a m h
    obtain ⟨b, combine_algebra_blocks, r⟩ := ex a m
    by_cases z : b = 0
    · simpa [z] using r
    have p := pos b combine_algebra_blocks z
    have bracket_quadratic_form_le := inv _ _ _ _ r r
    have definable_formula_exists_arrays := nn _ (S.add_mem m (S.nsmul_mem combine_algebra_blocks 2))
    rw [pairing_add_smul_left, pairing_add_smul_right_1, pairing_add_smul_right_1] at bracket_quadratic_form_le definable_formula_exists_arrays
    have eva_104 := inv _ _ _ _ r (ih b combine_algebra_blocks (by push_cast at *; omega))
    rw [pairing_add_smul_left] at eva_104
    push_cast at eva_104
    omega

def mul_pow_add_sq_le : compatible_residues →+* ZMod 4 := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) 4).comp compatible_residues.subtype
theorem map_local_parameter_mod_four (a : Matrix ι ι ℤ) : mul_pow_add_sq_le.mapMatrix (local_parameter compatible_residues a) = local_parameter (ZMod 4) a := by ext; simp
theorem inj (int_matrix_to_rat : multivariate_polynomial_condition_3) : Function.Injective (Int.cast : ℤ → compatible_residues) :=
  (injective_iff_map_eq_zero (Int.castRingHom compatible_residues)).2 fun b h => zero_dvd_iff.1 (int_matrix_to_rat.2.2.2.1 0 b 0 ((smul_zero _).trans h.symm))

variable {Γ : Type} [Group Γ] {L : DerivationEmbeddingInvariance Γ ι}
theorem supported_monomial_degree_bound (s : Γ) : L.ρ s * L.ρ s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
theorem dot_product_singleton_words (s : Γ) : L.ρ s⁻¹ * L.ρ s = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
theorem affine_relation_arithmetic_action (exists_spanning_field_generators : lie_subspace_compatible L L) (s : Γ) (a : Matrix ι ι ℤ) (m : a ∈ Hom L L ⊥) : ∃ a' ∈ Hom L L ⊥, local_parameter compatible_residues a' = L.ρ s * local_parameter compatible_residues a * L.ρ s⁻¹ :=
  let ⟨a', m', e⟩ := exists_spanning_field_generators s a m
  ⟨a', m', by rw [e, Matrix.mul_assoc, supported_monomial_degree_bound, Matrix.mul_one]⟩

theorem triv (int_matrix_to_rat : multivariate_polynomial_condition_3) (modular_matrix_condition_of_polynomial_condition_1 : residue_matrix_condition_6) {χ : Γ → compatible_residues} (cont_diff_and_polynomial_of_linear_generators : GeneratedDegreeBound χ L) (exists_spanning_field_generators : lie_subspace_compatible L L) {s : Γ} (hs : mul_pow_add_sq_le.mapMatrix (L.ρ s) = 1) :
    ∀ a ∈ Hom L L ⊥, local_parameter compatible_residues a = L.ρ s * local_parameter compatible_residues a * L.ρ s⁻¹ := by
  obtain ⟨E, -, ⟨-, pd⟩, hE⟩ := cont_diff_and_polynomial_of_linear_generators
  have hs' : mul_pow_add_sq_le.mapMatrix (L.ρ s⁻¹) = 1 := by rw [← one_mul (mul_pow_add_sq_le.mapMatrix _), ← hs, ← map_mul, supported_monomial_degree_bound, map_one, hs]
  refine exists_base_coordinates_of_galois_stable_line (E := E) (CanonicalAnticommutationRelations := fun a a' => local_parameter compatible_residues a' = L.ρ s * local_parameter compatible_residues a * L.ρ s⁻¹) (fun a m z => ?_) (fun a m => ?_) fun a a' b b' p q => inj int_matrix_to_rat ?_
  · have := pairing_self_pos_of_commute pd m.1 fun e => z (by ext i k; simpa using congrFun (congrFun e i) k)
    rw [← local_parameter_cross_product_bound] at this
    exact_mod_cast this
  · obtain ⟨a', m', e⟩ := affine_relation_arithmetic_action exists_spanning_field_generators s a m
    have f := congrArg mul_pow_add_sq_le.mapMatrix e
    rw [map_mul, map_mul, hs, hs', one_mul, mul_one, map_local_parameter_mod_four, map_local_parameter_mod_four] at f
    choose b hb using fun i k => (ZMod.intCast_eq_intCast_iff_dvd_sub (a i k) (a' i k) 4).1 (congrFun (congrFun f i) k).symm
    have g : 4 • Matrix.of b = a' - a := by ext i k; rw [Matrix.sub_apply, hb, Matrix.smul_apply, nsmul_eq_mul]; rfl
    exact ⟨.of b, (modular_matrix_condition_of_polynomial_condition_1 Γ ι ι L L).1 ⊥ 4 _ four_pos (g ▸ sub_mem m' m), by rw [g, add_sub_cancel, e]⟩
  · rw [local_parameter_cross_product_bound, local_parameter_cross_product_bound, p, q, pairing_conjugation_invariant (dot_product_singleton_words s) (supported_monomial_degree_bound s) (hE s)]
end TorsionPoints_1.P.normalized_place_data

open Matrix TorsionPoints_1.P.normalized_place_data in
theorem TorsionPoints_1.P.paired_frame_bound_of_det (int_matrix_to_rat : TorsionPoints_1.multivariate_polynomial_condition_3) (modular_matrix_condition_of_polynomial_condition_1 : TorsionPoints_1.residue_matrix_condition_6) (h_arg_1431 : TorsionPoints_1.residue_ring_matrix_condition) : TorsionPoints_1.analytic_differentiation_principle := by
  intro Γ ι _ _ _ L χ N Δ cont_diff_and_polynomial_of_linear_generators exists_spanning_field_generators ⟨is_compatible_lie_extension, pr⟩
  classical
  let π : Δ →* (Matrix ι ι (ZMod 4))ˣ := (((mul_pow_add_sq_le.mapMatrix : Matrix ι ι compatible_residues →+* _) : Matrix ι ι compatible_residues →* _).comp (L.ρ.comp Δ.subtype)).toHomUnits
  have eq : ∀ s t : Δ, π s = π t → ∀ a ∈ Hom L L ⊥, L.ρ s * local_parameter compatible_residues a * L.ρ (s : Γ)⁻¹ = L.ρ t * local_parameter compatible_residues a * L.ρ (t : Γ)⁻¹ := fun s t h a m => by
    have k : π (t⁻¹ * s) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
    have e := triv int_matrix_to_rat modular_matrix_condition_of_polynomial_condition_1 cont_diff_and_polynomial_of_linear_generators exists_spanning_field_generators (s := (t : Γ)⁻¹ * s) (congrArg Units.val k) a m
    conv_rhs => rw [e]
    simp only [← Matrix.mul_assoc, ← map_mul]
    rw [Matrix.mul_assoc _ _ (L.ρ (t : Γ)⁻¹), ← map_mul]
    congr 3 <;> group
  choose rep hr using fun g : π.range => g.2
  let _ := Fintype.ofFinite π.range
  refine ⟨Fintype.card π.range, ?_, mul_pos Fintype.card_pos is_compatible_lie_extension, fun x => ?_⟩
  · have := Nat.card_le_card_of_injective (fun g : π.range => g.1.1) fun g g' h => Subtype.ext (Units.ext h)
    rwa [card_matrix, Nat.card_zmod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
  obtain ⟨y, my, hy⟩ := pr x
  choose c com_124 hc using fun g => affine_relation_arithmetic_action exists_spanning_field_generators (rep g) y my
  have bounded_complexity_polynomial_locus : local_parameter compatible_residues (∑ g, c g) = ∑ g, L.ρ (rep g) * local_parameter compatible_residues y * L.ρ (rep g : Γ)⁻¹ := by
    rw [show local_parameter compatible_residues (∑ g, c g) = ∑ g, local_parameter compatible_residues (c g) from map_sum (Int.castRingHom compatible_residues).mapMatrix c _]
    simp only [hc]
  refine ⟨∑ g, c g, ⟨(sum_mem fun g _ => com_124 g).1, fun t mt => ?_⟩, fun z prime_ideal_matrix_lift => ?_⟩
  · rw [bounded_complexity_polynomial_locus, Matrix.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft (π.rangeRestrict ⟨t, mt⟩)), Matrix.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [eq _ (⟨t, mt⟩ * rep g) (by rw [hr, map_mul, hr]; rfl) y my]
    simp only [Subgroup.coe_mul, _root_.mul_inv_rev, map_mul, Matrix.mul_assoc, dot_product_singleton_words, Matrix.mul_one]
  have tr : ∀ g, (c g * z).trace = (y * z).trace := fun g => inj int_matrix_to_rat (by
    rw [trace_mul_eq_sum, trace_mul_eq_sum, local_parameter_mul, local_parameter_mul, hc, Matrix.mul_assoc, ← prime_ideal_matrix_lift.2 _ (inv_mem (rep g).2), ← Matrix.mul_assoc, trace_mul_comm]
    simp only [← Matrix.mul_assoc, dot_product_singleton_words, Matrix.one_mul])
  have h := hy z ⟨prime_ideal_matrix_lift.1, fun s m => prime_ideal_matrix_lift.2 s (bot_le (a := Δ) m)⟩
  rw [Matrix.sub_mul, trace_sub, sub_eq_zero] at h ⊢
  rw [Matrix.sum_mul, trace_sum, mul_smul, Matrix.smul_mul, trace_smul, h]
  simp only [tr, Finset.sum_const, Finset.card_univ]
