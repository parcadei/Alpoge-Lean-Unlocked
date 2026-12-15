import P.Algebraic_M91589

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
open Hyperbolic_1

section
variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {R : Subalgebra k K}

private theorem torus_value_eq_apply (φ : TorusCoordinateRealization R) {a : K} (ha : a ∈ R) :
    φ.val a = (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ := by
  simp [TorusCoordinateRealization.val, ha]

private theorem coordinate_value_mul (φ : TorusCoordinateRealization R) {a b : K} (ha : a ∈ R) (hb : b ∈ R) :
    φ.val (a * b) = φ.val a * φ.val b := by
  rw [torus_value_eq_apply φ (R.mul_mem ha hb), torus_value_eq_apply φ ha, torus_value_eq_apply φ hb]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ ⟨b, hb⟩

private theorem val_pow_1 (φ : TorusCoordinateRealization R) {a : K} (ha : a ∈ R) (e : ℕ) : φ.val (a ^ e) = φ.val a ^ e := by
  induction e with
  | zero =>
    rw [pow_zero, pow_zero, torus_value_eq_apply φ R.one_mem]
    exact map_one (show R →ₐ[k] ℂ from φ)
  | succ e ih => rw [pow_succ, coordinate_value_mul φ (R.pow_mem ha e) ha, ih, pow_succ]

private theorem place_unit_ne_zero (φ : TorusCoordinateRealization R) {a : K} (ha : a ∈ R) (ha' : a⁻¹ ∈ R) (h0 : a ≠ 0) : φ.val a ≠ 0 := by
  intro h
  have h1 := coordinate_value_mul φ ha ha'
  rw [mul_inv_cancel₀ h0, h, zero_mul] at h1
  rw [torus_value_eq_apply φ R.one_mem] at h1
  exact one_ne_zero ((map_one (show R →ₐ[k] ℂ from φ)).symm.trans h1)

omit [Algebra k ℂ] in
private theorem dominates_mul_left {κ : Type} (g : κ → K) (f c : K) (h : Dominates_1 k g f) :
    Dominates_1 k (fun j => c * g j) (c * f) := by
  intro O hO
  obtain ⟨j, hj⟩ := h O hO
  exact ⟨j, by rw [map_mul, map_mul]; gcongr⟩

end

theorem existence_condition_holds_1 : existence_condition_4 := by
  intro noe_100 hcp k K _ _ _ _ n ξ t Δ Z int_109 ι _ g f hg hf hdom
  obtain ⟨-, hrange, prime_bound_le, com_102, exi_115⟩ := hcp k K n ξ t Δ Z int_109
  set R := localized_coordinate_algebra ξ t Δ
  set δ := MvPolynomial.aeval ξ Δ
  have hδ : δ ∈ R := by
    have h1 : δ ∈ Algebra.adjoin k (Set.range ξ) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨Δ, rfl⟩
    exact Algebra.adjoin_mono ((Set.subset_insert _ _).trans (Set.subset_insert _ _)) h1
  have prime_measure_eq_3 : δ⁻¹ ∈ R := Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have szp_100 : ∀ᶠ e : ℕ in Filter.atTop, (∃ S : Polynomial (MvPolynomial (Fin n) k), eval_section_at_point ξ t S = δ ^ e * f) ∧
      ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) k), eval_section_at_point ξ t S = δ ^ e * g i :=
    (exi_115 f hf).and (Filter.eventually_all.2 fun i => exi_115 (g i) (hg i))
  obtain ⟨e, ⟨F, hF⟩, hG⟩ := szp_100.exists
  choose G hG using hG
  obtain ⟨B, hB⟩ := noe_100 k K ι n ξ t Δ Z F G int_109 (by
    simp only [hF, hG]
    exact dominates_mul_left g f _ hdom)
  refine ⟨B, fun φ => ?_⟩
  have hp : (φ.exi_110 ξ, φ.val t) ∈ Z.homogeneous_system_of_integral_extension := hrange ▸ ⟨φ, rfl⟩
  have hB' := hB _ hp
  have h_loc_21446 : δ ^ e ∈ R := R.pow_mem hδ e
  rw [← (com_102 F).2 φ, hF, coordinate_value_mul φ h_loc_21446 hf, val_pow_1 φ hδ] at hB'
  have h_loc_83 : (fun j => eval_nested_mv_polynomial (complexify_polynomial (G j)) (φ.exi_110 ξ, φ.val t)) = fun j => φ.val δ ^ e * φ.val (g j) := by
    funext j
    rw [← (com_102 (G j)).2 φ, hG, coordinate_value_mul φ h_loc_21446 (hg j), val_pow_1 φ hδ]
  rw [h_loc_83] at hB'
  have eva_108 : 0 < ‖φ.val δ ^ e‖ ^ 2 := by
    have := place_unit_ne_zero φ hδ prime_measure_eq_3 prime_bound_le
    exact pow_pos (norm_pos_iff.2 (pow_ne_zero _ this)) 2
  have h_loc_16538 : exists_bounded_radical_certificate (fun j => φ.val δ ^ e * φ.val (g j)) = ‖φ.val δ ^ e‖ ^ 2 * exists_bounded_radical_certificate (φ.exi_110 g) := by
    simp only [exists_bounded_radical_certificate, TorusCoordinateRealization.exi_110, norm_mul, mul_pow, Finset.mul_sum]
  rw [h_loc_16538, norm_mul, mul_pow, mul_left_comm] at hB'
  exact le_of_mul_le_mul_left hB' eva_108

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
