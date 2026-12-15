module
public import P.LocalValuationCondition_M30898
public import P.RadialDerivationBasisFormula_M09782

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.ArithmeticValuations.local_field_criterion_of_etale_approximation
open AlgebraicGeometry IsLocalRing w_arith.V.SchemeSetting_1 ProperIntegralVariety

variable {k : Type} [Field k] {V : ProperIntegralVariety k}

theorem exists_nonzero_on_affine_open {Y : V.X.IdealSheafData} (hY : Y ≠ ⊥) {U : V.X.affineOpens}
    (hU : ∃ x, x ∈ U.1) : ∃ x ∈ U.1, ∃ f ∈ point_function_set Y x, f ≠ 0 := by
  obtain ⟨U', hU'⟩ : ∃ U' : V.X.affineOpens, Y.ideal U' ≠ ⊥ := by
    by_contra! H
    exact hY (Scheme.IdealSheafData.ext (funext H))
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU'
  obtain ⟨z, hz⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1
    fun hb => ha0 ((basicOpen_eq_bot_iff a).1 hb)
  obtain ⟨x, hx⟩ := hU
  obtain ⟨y, h_arg_12830, hyU⟩ := nonempty_preirreducible_inter U'.1.isOpen U.1.isOpen
    ⟨z, V.X.basicOpen_le a hz⟩ ⟨x, hx⟩
  have : Nonempty U'.1 := ⟨⟨y, h_arg_12830⟩⟩
  refine ⟨y, hyU, _, ⟨U', h_arg_12830, a, ha, rfl⟩, ?_⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField V.X h_arg_12830 a]
  exact fun h0 => ha0 (Scheme.germToFunctionField_injective V.X U'.1 (h0.trans (map_zero _).symm))

theorem exists_ne_zero_of_regular_on_affine_open {Y : V.X.IdealSheafData} (hY : Y ≠ ⊥) {U : V.X.affineOpens}
    (hU : ∃ x, x ∈ U.1) {n : ℕ} {h : Fin n → V.K} (hh : regular_on_affine_open Y U h) : ∃ i, h i ≠ 0 := by
  obtain ⟨x, hx, f, hf, eq_zero_of_rat_mul_integral⟩ := exists_nonzero_on_affine_open hY hU
  obtain ⟨c, -, rfl⟩ := (hh x hx f).1 hf
  by_contra! H
  simp [H] at eq_zero_of_rat_mul_integral

theorem local_generator_mem_stalk_ideal {W : V.X.IdealSheafData} {U : V.X.affineOpens} {x : V.X}
    (hx : x ∈ U.1) {n : ℕ} {j : Fin n → V.K} (hj : regular_on_affine_open W U j) (l : Fin n) : j l ∈ point_function_set W x := by
  refine (hj x hx (j l)).2 ⟨fun i => if i = l then 1 else 0, fun i => ?_, by simp [ite_mul]⟩
  dsimp only
  split_ifs
  · exact ⟨1, map_one _⟩
  · exact ⟨0, map_zero _⟩

theorem valuation_formal_series {Y : V.X.IdealSheafData} {U : V.X.affineOpens} {x : V.X} (hx : x ∈ U.1)
    {n : ℕ} {h : Fin n → V.K} (hh : regular_on_affine_open Y U h) {O : ValuationSubring V.K}
    (hO : ∀ f, formal_series_relation x f → f ∈ O) {i₀ : Fin n} (hi₀ : ∀ i, O.valuation (h i) ≤ O.valuation (h i₀))
    {f : V.K} (hf : f ∈ point_function_set Y x) : O.valuation f ≤ O.valuation (h i₀) := by
  obtain ⟨c, hc, rfl⟩ := (hh x hx f).1 hf
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO _ (hc i)))).trans (hi₀ i)

theorem det_log_derivatives {K : Type} [Field K] [CharZero K] {m : ℕ} (d : Fin m → Derivation ℚ K K) (u : Fin m → K) :
    (Matrix.of fun a b => d b (u a) / u a).det = (∏ a, u a)⁻¹ * exists_section_derivative_matrix d u := by
  rw [← Finset.prod_inv_distrib, exists_section_derivative_matrix, ← Matrix.det_mul_column]
  congr 1
  ext a b
  simp [div_eq_inv_mul]

end w_arith.MonotoneChainCompleteness.ArithmeticValuations.local_field_criterion_of_etale_approximation

namespace w_arith.MonotoneChainCompleteness.ArithmeticValuations
open AlgebraicGeometry IsLocalRing w_arith.V.SchemeSetting_1 ProperIntegralVariety local_field_criterion_of_etale_approximation

theorem local_number_field_of_finite_place_conditions : local_field_criterion_of_etale_approximation := by
  intro h_loc_12429 h_loc_5254 hFE h_loc_16078 k _ _ V U s n t τ aev_100 K φ κ Y W c h j hU ht has_deriv_at_radial_eval hK hκ hM hY hW
  obtain ⟨h_mem_1528, h_ne_zero_699, h_loc_2456⟩ := hM
  obtain ⟨i', hi'⟩ := exists_ne_zero_of_regular_on_affine_open h_mem_1528 hU hY
  refine ⟨⟨i', hi'⟩, exists_ne_zero_of_regular_on_affine_open h_ne_zero_699 hU hW, fun l hl O hO h_loc_20009 => ?_⟩
  have h_loc_852 : IsDivisorial_1 k V.dim O := h_loc_16078 k V.K V.dim O hO
  let S : Subalgebra k V.K := { O.toSubring with algebraMap_mem' := h_loc_852.1 }
  have hreg : ∀ f, (∀ x ∈ U.1, formal_series_relation x f) → f ∈ O := fun f hf =>
    Algebra.adjoin_le (S := S) (by rintro _ ⟨i, rfl⟩; exact h_loc_20009.2 i) ((ht f).1 hf)
  obtain ⟨x, hxU, hdom⟩ := h_loc_12429 k V U O hU hreg
  have h_loc_4605 : ∀ f, formal_series_relation x f → f ∈ O := by
    rintro f ⟨a, rfl⟩
    exact hdom.1 a
  have h_loc_8506 : κ ≠ 0 := fun h0 => (hκ x hxU).1 (by simp [h0])
  have h_le_170 : φ ≠ 0 := fun h0 => hK.1 (by simp [h0])
  have hη : top_form_regular_at x (κ⁻¹ • φ • plucker_coordinates τ) := by
    rw [hK.2 x κ⁻¹]
    have := (hκ x hxU).2.2
    rwa [inv_div, div_eq_inv_mul] at this
  obtain ⟨u, g, f, h_loc_21073, eq_zero_of_rat_mul_integral, h_loc_6097, h_mem_2452⟩ :=
    h_loc_2456 x O h_loc_852 h_loc_4605 hdom.2 _ hη (j l) (local_generator_mem_stalk_ideal hxU hW l)
  have h_loc_2086 := is_integral_at_place.radial_derivation_basis_formula hFE (h_loc_5254 k V) aev_100 has_deriv_at_radial_eval h_loc_6097
  have h_mem_12 : κ⁻¹ * φ = g * (Matrix.of fun a b => aev_100 b (u a) / u a).det := by
    rw [h_loc_2086, det_log_derivatives]
    ring
  set D := (Matrix.of fun a b => aev_100 b (u a) / u a).det
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp [h_loc_8506, h_le_170] at h_mem_12
  have : Nonempty (Fin n) := ⟨i'⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => O.valuation (h i)
  refine ⟨u, i₀, ?_⟩
  have bounded_field_representation_one : κ / (φ * j l) * D * (j l * g) = 1 := by
    calc κ / (φ * j l) * D * (j l * g) = κ * (g * D) / φ := by field_simp
      _ = 1 := by rw [← h_mem_12]; field_simp
  have hlo_102 : (κ / (φ * j l)) ^ c.den * h i₀ ^ c.num * D ^ c.den * (j l * g) ^ c.den = h i₀ ^ c.num := by
    calc _ = (κ / (φ * j l) * D * (j l * g)) ^ c.den * h i₀ ^ c.num := by ring
      _ = h i₀ ^ c.num := by rw [bounded_field_representation_one, one_pow, one_mul]
  have hA : O.valuation ((j l * g) ^ c.den) ≠ 0 := by simp [hl, hg0]
  have h_le_7658 : O.valuation ((j l * g) ^ c.den) ≤ O.valuation (h i₀ ^ c.num) := by
    have hsplit : (j l * g) ^ c.den = ((j l * g) ^ c.den / f ^ c.num) * f ^ c.num := by
      field_simp
    rw [hsplit, map_mul]
    refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 h_mem_2452)).trans ?_
    rw [map_pow, map_pow]
    exact pow_le_pow_left' (valuation_formal_series hxU hY h_loc_4605 hi₀ h_loc_21073) _
  rw [← hlo_102, map_mul] at h_le_7658
  have := mul_le_mul_left h_le_7658 (O.valuation ((j l * g) ^ c.den))⁻¹
  rwa [mul_assoc, mul_inv_cancel₀ hA, mul_one] at this

end w_arith.MonotoneChainCompleteness.ArithmeticValuations
