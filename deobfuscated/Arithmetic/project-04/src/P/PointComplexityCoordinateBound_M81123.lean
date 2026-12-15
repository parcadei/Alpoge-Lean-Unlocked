module
public import P.BoundedOfVariableOrConstant_M12412
public import P.AlgOfSizeMono_M93377
public import P.CartierDivisorDerivationBound_M89899
public import P.MajorantIterateMono_M59696
public import P.RegularNonzeroOfNonempty_M51497

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.local_valuation_condition_7
open AbcStatement_1 NumberField Height Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1
  w_arith.V.SchemeSetting_1 ProperIntegralVariety

variable {k : Type} [Field k] [NumberField k] {V : ProperIntegralVariety k} {q s : ℕ}

private theorem point_complexity_coordinate_bound {G : ℕ → ℕ} (hG : Num_100 G) (hS : Pol_100.EquivariantRadialContraction G) {n : ℕ}
    {K F : Type} [Field K] [CharZero K] [Field F] {y : Fin n → K} (hy : AlgebraicIndependent ℚ y)
    {z : FieldValuedPoint K F} {g : ℕ} (hz : point_complexity_bound (G g) y z) {a b : K} (ha : Alg_102 g y a)
    (hb : Alg_102 g y b) (ha0 : a ≠ 0) (analytic_polynomial_condition_of_special_linear : b ≠ 0) :
    a / b ∈ z.A ∧ z.val (a / b) = z.val a / z.val b := by
  obtain ⟨h_le_6884, -, -, -⟩ := specialization_bound_of_alg_size hG hS hy hz ha ha0
  obtain ⟨-, h_loc_5200, hbv, -⟩ := specialization_bound_of_alg_size hG hS hy hz hb analytic_polynomial_condition_of_special_linear
  rw [div_eq_mul_inv]
  exact ⟨z.A.mul_mem h_le_6884 h_loc_5200, by rw [residue_congr_mul z h_le_6884 h_loc_5200, hbv, div_eq_mul_inv]⟩

private theorem logarithmic_growth_inequalities {G : ℕ → ℕ} (hG : Num_100 G) (g : ℕ) :
    g ≤ triple_iterate_succ G g ∧ G (G g) ≤ triple_iterate_succ G g ∧ G (G (G g)) ≤ triple_iterate_succ G g ∧
      G g ≤ G (triple_iterate_succ G g) := by
  obtain ⟨h1, h2, -⟩ := degree_cost_le_iterate hG (fun _ _ => 0) g 0
  have h3 := prime_power_window_bounds_1 hG (G (G g))
  exact ⟨by omega, by omega, h2, hG.1 (by omega)⟩

theorem derivation_basis_size_bound (h_loc_5254 : number_field_valuation_approximation) (hFE : number_field_extension_condition_11) (hCF : local_valuation_condition_3)
    {G : ℕ → ℕ} (hG : Num_100 G) (hS : Pol_100.EquivariantRadialContraction G) (h_loc_18499 : number_field_valuation_condition_104 G) {g : ℕ}
    (𝒜 : V.PolynomialReconstructionConditions q s) (h𝒜 : 𝒜.Pol_100 g) (aev_100 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (has_deriv_at_radial_eval : ∀ a b, aev_100 b (𝒜.τ a) = if a = b then 1 else 0) {K : V.CartierDivisor} {φ κ : V.K}
    {i : Fin (q + 1)} (hK : K.is_admissible_volume_form (φ • plucker_coordinates 𝒜.τ)) (hφ : Alg_102 g 𝒜.τ φ)
    (hκ : 𝒜.IntegralMonicRelation g K i κ) (hU : ∃ x, x ∈ (𝒜.U i).1) {F : Type} [Field F] [NumberField F]
    (z : FieldValuedPoint V.K F) (hz : point_complexity_bound (G (triple_iterate_succ G g)) 𝒜.τ z) (w : Place_1 F)
    (hb : ∀ j, w.norm (z.val (𝒜.t i j)) ≤ w.bound (counting_profile_condition_factorial (triple_iterate_succ G g))) :
    ∃ u : Fin V.dim → V.K, (∀ l, Alg_102 (G (triple_iterate_succ G g)) 𝒜.τ (u l)) ∧
      (pair_of_derivation_basis_1 𝒜 aev_100).der_117 u ≠ 0 ∧
      -Real.log (w.norm (z.val κ / z.val φ)) ≤
        Real.log (w.norm (z.val ((pair_of_derivation_basis_1 𝒜 aev_100).der_117 u))) - local_height_1 w (z.val ∘ u) +
          Real.log (w.bound (counting_profile_condition_factorial (G (triple_iterate_succ G g)))) := by
  obtain ⟨hg1, h_le_5658, -, h_le_422⟩ := logarithmic_growth_inequalities hG g
  have h_le_170 : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have h_loc_8506 : κ ≠ 0 := regular_nonzero_of_nonempty hU hκ.1
  have hsize : Alg_102 (G (G g)) 𝒜.τ (κ / φ) :=
    (alg_of_size_combination_bound hG hS 𝒜.independent hκ.2 hφ hφ).1
  have com_102 :=
    (point_complexity_coordinate_bound hG hS 𝒜.independent (point_complexity_bound_antitone h_le_422 hz) hκ.2 hφ h_loc_8506 h_le_170).2
  obtain ⟨u, hu, blo_104, hle⟩ :=
    h_loc_18499 (triple_iterate_succ G g) (pair_of_derivation_basis_1 𝒜 aev_100) (reconstruction_index 𝒜) s (𝒜.t i) (κ / φ)
    (polynomial_reconstruction_bound h𝒜 (degree_cost_le_iterate hG (fun _ _ => 0) g 0).1 aev_100)
    (derivation_index_admissible 𝒜 aev_100 has_deriv_at_radial_eval)
    (le_trans (by have := h𝒜.1; omega) hg1) (fun j => alg_111 hg1 (h𝒜.2 i j))
    (alg_111 h_le_5658 hsize)
    (fun O hO => cartier_divisor_derivation_bound hFE h_loc_5254 hCF 𝒜 aev_100 has_deriv_at_radial_eval hK hκ.1 hU O hO) F z w
    hz hb
  refine ⟨u, hu, blo_104, ?_⟩
  rw [← com_102]
  exact hle

theorem radial_contraction_derivation_bound {G : ℕ → ℕ} (hG : Num_100 G) (hS : Pol_100.EquivariantRadialContraction G) (h_loc_1261 : number_field_valuation_bound_7 G)
    (h_ne_zero_1014 : local_germ_bound_of_derivative_valuations G) {g : ℕ} (𝒜 : V.PolynomialReconstructionConditions q s) (h𝒜 : 𝒜.Pol_100 g)
    (aev_100 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (has_deriv_at_radial_eval : ∀ a b, aev_100 b (𝒜.τ a) = if a = b then 1 else 0)
    {K D : V.CartierDivisor} {φ κ h : V.K} {i : Fin (q + 1)} (hK : K.is_admissible_volume_form (φ • plucker_coordinates 𝒜.τ))
    (hφ : Alg_102 g 𝒜.τ φ) (hκ : 𝒜.IntegralMonicRelation g K i κ) (hU : ∃ x, x ∈ (𝒜.U i).1)
    (hD : D.vojta_conjecture_for_places)
    (hh : 𝒜.IntegralMonicRelation g D i h) {F : Type} [Field F] [NumberField F] (z : FieldValuedPoint V.K F)
    (hz : point_complexity_bound (G (triple_iterate_succ G g)) 𝒜.τ z) (w : Place_1 F)
    (hb : ∀ j, w.norm (z.val (𝒜.t i j)) ≤ w.bound (counting_profile_condition_factorial (triple_iterate_succ G g))) :
    ∃ u : Fin V.dim → V.K, (∀ l, Alg_102 (triple_iterate_succ G g) 𝒜.τ (u l)) ∧
      (pair_of_derivation_basis_1 𝒜 aev_100).der_117 u ≠ 0 ∧
      -Real.log (w.norm (z.val κ / z.val φ * z.val h)) ≤
        Real.log (w.norm (z.val ((pair_of_derivation_basis_1 𝒜 aev_100).der_117 u))) +
          Real.log (w.bound (counting_profile_condition_factorial (G (triple_iterate_succ G g)))) := by
  obtain ⟨hg1, h_le_5658, h_arg_12719, h_le_422⟩ := logarithmic_growth_inequalities hG g
  have h_le_170 : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have h_loc_8506 : κ ≠ 0 := regular_nonzero_of_nonempty hU hκ.1
  have log_height_linear_family : h ≠ 0 := regular_nonzero_of_nonempty hU hh.1
  have h_mem_2380 := point_complexity_bound_antitone h_le_422 hz
  have hsize : Alg_102 (G (G (G g))) 𝒜.τ (κ / φ * h) :=
    (alg_of_size_combination_bound hG hS 𝒜.independent hκ.2 hφ hh.2).2
  obtain ⟨hlo_100, hq⟩ := point_complexity_coordinate_bound hG hS 𝒜.independent h_mem_2380 hκ.2 hφ h_loc_8506 h_le_170
  obtain ⟨weighted_polynomial_element_1, -, -, -⟩ := specialization_bound_of_alg_size hG hS 𝒜.independent h_mem_2380 hh.2 log_height_linear_family
  have com_102 : z.val (κ / φ * h) = z.val κ / z.val φ * z.val h := by
    rw [residue_congr_mul z hlo_100 weighted_polynomial_element_1, hq]
  have hfr : rational_derivation_coordinate_condition_1 (triple_iterate_succ G g) 𝒜.τ aev_100 (𝒜.t i) (κ / φ * h) :=
    derivation_coordinate_change (by have := prime_power_window_bounds_1 hG (G g); omega)
      (h_loc_1261 g k V q s 𝒜 aev_100 K D φ κ h i h𝒜 has_deriv_at_radial_eval hU hK hκ.1 hD hh)
  obtain ⟨u, hu, blo_104, hle⟩ :=
    h_ne_zero_1014 (triple_iterate_succ G g) (pair_of_derivation_basis_1 𝒜 aev_100) (reconstruction_index 𝒜) s (𝒜.t i) (κ / φ * h)
    (polynomial_reconstruction_bound h𝒜 (degree_cost_le_iterate hG (fun _ _ => 0) g 0).1 aev_100)
    (derivation_index_admissible 𝒜 aev_100 has_deriv_at_radial_eval)
    (le_trans (by have := h𝒜.1; omega) hg1) (fun j => alg_111 hg1 (h𝒜.2 i j))
    (alg_111 h_arg_12719 hsize) hfr F z w hz hb
  refine ⟨u, hu, blo_104, ?_⟩
  rw [← com_102]
  exact hle

end w_arith.MonotoneChainCompleteness.local_valuation_condition_7
