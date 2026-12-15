import Mathlib
import P.LogProductRatioLeMatrixBound_M18978
import P.WeierstrassMapAdditive_M72305
import P.WeierstrassFieldConditionHolds_M29465

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.G.WeierstrassExtensions

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem cubic_constant_coeff (L : PeriodPair) (c : ℂ) :
    (residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation L c).coeff 1 = c ^ 2 / 3 - L.g₂ / 4 ∧
      (residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation L c).coeff 0 = c ^ 3 / 27 - L.g₂ * c / 12 - L.g₃ / 4 := by
  have e : residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation L c = X ^ 3 + C (3 * (c / 3)) * X ^ 2 +
      C (3 * (c / 3) ^ 2 - L.g₂ / 4) * X +
      C ((c / 3) ^ 3 - (c / 3) * (L.g₂ / 4) - L.g₃ / 4) := by
    simp only [residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation, map_sub, map_mul, map_pow, map_ofNat]
    ring
  have k : ∀ a b d : ℂ, (X ^ 3 + C a * X ^ 2 + C b * X + C d : ℂ[X]).coeff 1 = b ∧
      (X ^ 3 + C a * X ^ 2 + C b * X + C d : ℂ[X]).coeff 0 = d := fun a b d => by
    constructor <;> simp [coeff_X, coeff_C, coeff_X_pow]
  rw [e, (k _ _ _).1, (k _ _ _).2]
  constructor <;> ring

theorem lattice_cubic_identity (σ : ℂ →+* ℂ) (L L' : PeriodPair) (c : ℂ)
    (h : residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation L' (σ c) = (residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation L c).map σ) :
    L'.g₂ = σ L.g₂ ∧ L'.g₃ = σ L.g₃ := by
  have h1 := congrArg (fun p : ℂ[X] => p.coeff 1) h
  have h0 := congrArg (fun p : ℂ[X] => p.coeff 0) h
  simp only [coeff_map, (cubic_constant_coeff L c).1, (cubic_constant_coeff L c).2, (cubic_constant_coeff L' (σ c)).1,
    (cubic_constant_coeff L' (σ c)).2, map_sub, map_div₀, map_pow, map_mul, map_ofNat] at h1 h0
  have e2 : L'.g₂ = σ L.g₂ := by linear_combination (-4) * h1
  refine ⟨e2, ?_⟩
  rw [e2] at h0
  linear_combination (-4) * h0

theorem marked_label_span_eq_zmultiples (l : ℂ) (L L' : PeriodPair) (hc : residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation L (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) = residue_matrix_condition_6.f l) (w : ℂ)
    (hL' : period_pair_compatibility_1 L L' w) :
    residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_kernel_subgroup L L' (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) (residue_matrix_condition_6.MarkedLabel l) = AddSubgroup.zmultiples (period_point L l w) := by
  obtain ⟨log_height_add_le_of_finrank_le, exists_det_difference_representation, -⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2.weierstrass_map_additive l L hc
  have hk : ∀ k : ℤ, period_point L l ((k : ℂ) * w) = k • period_point L l w := by
    intro k
    have := map_zsmul (residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2.marked_curve_uniformization l L log_height_add_le_of_finrank_le) k w
    rw [zsmul_eq_mul] at this
    exact this
  rw [residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2.period_kernel_eq_lattice_map l L L' log_height_add_le_of_finrank_le]
  ext T
  rw [AddSubgroup.mem_map, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨k, hk'⟩ := (hL' z).1 hz
    refine ⟨k, ?_⟩
    have e : z = (z - (k : ℂ) * w) + (k : ℂ) * w := by ring
    change k • period_point L l w = residue_matrix_condition_6.WeierstrassPolynomials_1.U.point_of_period_pair L (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) (residue_matrix_condition_6.MarkedLabel l) z
    rw [e, log_height_add_le_of_finrank_le, (exists_det_difference_representation _).2 hk', zero_add]
    exact (hk k).symm
  · rintro ⟨k, rfl⟩
    refine ⟨(k : ℂ) * w, (hL' _).2 ⟨k, by simp⟩, ?_⟩
    exact hk k

theorem period_point_torsion_of_multiple_mem_lattice (l : ℂ) (L : PeriodPair) (hc : residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation L (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) = residue_matrix_condition_6.f l) (w : ℂ)
    (N : ℕ) (hN : 0 < N) (hw : (N : ℂ) * w ∈ L.lattice) : IsOfFinAddOrder (period_point L l w) := by
  obtain ⟨log_height_add_le_of_finrank_le, exists_det_difference_representation, -⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2.weierstrass_map_additive l L hc
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨N, hN, ?_⟩
  have := map_nsmul (residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2.marked_curve_uniformization l L log_height_add_le_of_finrank_le) N w
  rw [nsmul_eq_mul] at this
  change N • residue_matrix_condition_6.WeierstrassPolynomials_1.U.point_of_period_pair L (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) (residue_matrix_condition_6.MarkedLabel l) w = 0
  rw [← (exists_det_difference_representation _).2 hw]
  exact this.symm

theorem weierstrass_number_field_condition_9 : EllipticFunctionArithmetic.G.weierstrass_arithmetic_condition_31 := by
  intro σ l L iterated_ratio_closure hc hs w N hN hw L' hL' w'' hw'' L'' h_loc_9724
  have h_mem_1872 : L.lattice ≤ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have h_le_610 : iterated_ratio_closure.lattice ≤ L''.lattice := fun z hz => (h_loc_9724 z).2 ⟨0, by simpa using hz⟩
  have h1 := residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_zeta_property_1 l L L' hc h_mem_1872
  have h2 := residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_zeta_property_1 (σ l) iterated_ratio_closure L'' hs h_le_610
  rw [marked_label_span_eq_zmultiples l L L' hc w hL'] at h1
  rw [marked_label_span_eq_zmultiples (σ l) iterated_ratio_closure L'' hs w'' h_loc_9724, hw'', ← AddMonoidHom.map_zmultiples] at h2
  have : Finite (AddSubgroup.zmultiples (period_point L l w)) :=
    (period_point_torsion_of_multiple_mem_lattice l L hc w N hN hw).finite_zmultiples
  have wed_100 := (residue_matrix_condition_6.F.weierstrass_field_condition_holds_2 ℂ ℂ σ l (map_of_real_mul σ l) (map_affine_some σ l)
    (AddSubgroup.zmultiples (period_point L l w))).2.2.2.2
  have ha : residue_matrix_condition_6.exists_adjoin_generator_smul_sq (σ l) = σ (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) := by simp [residue_matrix_condition_6.exists_adjoin_generator_smul_sq]
  refine lattice_cubic_identity σ L' L'' (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) ?_
  rw [← ha, h2, h1]
  convert wed_100 using 2

end

end EllipticFunctionArithmetic.G.WeierstrassExtensions

namespace EllipticFunctionArithmetic.G

theorem analytic_weierstrass_field_criterion : weierstrass_arithmetic_condition_31 := WeierstrassExtensions.weierstrass_number_field_condition_9

end EllipticFunctionArithmetic.G
