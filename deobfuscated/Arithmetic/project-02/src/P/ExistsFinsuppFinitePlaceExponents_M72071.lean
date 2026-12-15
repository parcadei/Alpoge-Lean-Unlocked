import P.LeThreeMulOfTwoLeGenus_M88861
import P.EvalWeightedHomogeneousScale_M24311
import P.TranslatedThresholdFamily_M97857

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ConePolynomialSystem

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 valued_extension_condition IsDedekindDomain
open scoped Classical

def curve_estimate_shift_by_log_norms : Prop := ∀ g d : ℕ, 2 ≤ g → ∃ B : ℝ, ∀ (m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε → ∃ A A' : ℝ, ∀ (F : Type) [Field F]
  [NumberField F] (C : SmoothCurve_1 F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ),
  finrank ℚ F ≤ d → C.prime_matrix_condition_of_siegel_geometry = g → C.uniform_mordell_bound_1 S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ s, valuation_threshold_condition C (l.valuation F).valuationSubring s ∧ weighted_product_le_of_bounds g s ≤ r l) → ∃ V : ℝ,
    V ≤ B * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)|) + A' ∧ (∀ h ∈ absolute_value_extension_estimate C 1, V ≤ h) ∧
    V + (m * (m - 1) / 2 * (∑ l ∈ S, (r l + 2 * ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A) ∈ absolute_value_extension_estimate C m

theorem exists_finsupp_finite_place_exponents {F : Type} [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (r : HeightOneSpectrum (𝓞 F) → ℝ) : ∃ R : FinitePlace F →₀ ℝ,
      (∀ l, R l = if l.maximalIdeal ∈ S then r l.maximalIdeal else 0) ∧
      R.sum (fun l k => k * sum_sq_norm_inner_matrix_mul_vec_eq l) = ∑ l ∈ S, r l * Real.log (Ideal.absNorm l.asIdeal) := by
  refine ⟨.onFinset (S.image FinitePlace.mk) (fun l => if l.maximalIdeal ∈ S then r l.maximalIdeal else 0) fun l hl =>
    Finset.mem_image.2 ⟨_, by_contra fun h => hl (if_neg h), FinitePlace.mk_maximalIdeal l⟩, fun l => rfl, ?_⟩
  rw [Finsupp.onFinset_sum _ (fun _ => by simp), Finset.sum_image fun a _ b _ h => FinitePlace.mk_eq_iff.1 h]
  exact Finset.sum_congr rfl fun l hl => by simp [sum_sq_norm_inner_matrix_mul_vec_eq, FinitePlace.maximalIdeal_mk, hl]

theorem lattice_convolution_bound (pl : AbsoluteValueExtensionLaws) (h_le_4422 : Scheme.valuation_level_zero_of_frobenius_lift) (h_loc_20310 : embedding_order_of_pair_size) (h_loc_8922 : intermediate_field_valuation_condition_1) (h_exists_155 : Base)
    (h_loc_6968 : arithmetic_place_condition_2) (h_arg_3723 : GermEmbedding) (h_arg_10562 : operator_matrix_transport_and_adjoint) (h_loc_1261 : Data_1.cone_system_linear_height_bound)
    (hSP : ∀ g, 2 ≤ g → SmoothCurve_1.sharp_mordell_conjecture_for_genus g) (h_le_6850 : number_field_absolute_value_bound_4) : curve_estimate_shift_by_log_norms := by
  intro g d hg
  obtain ⟨n, h_arg_1873, commuting_matrix_polynomial_relation⟩ := hSP g hg d
  obtain ⟨N₀, A₀, hfb⟩ := h_le_6850 g n hg
  obtain ⟨h_arg_9463, h_arg_8767, h_loc_16502⟩ := h_loc_1261 g ((N₀ + 1) ^ 2)
  refine ⟨h_arg_9463 * (|A₀| * |h_arg_1873|), fun m ε hm hε => ?_⟩
  obtain ⟨J, blo_104⟩ := modular_transition hg hε
  have hpa : |h_arg_1873| + 1 ≠ 0 := by positivity
  have h_ne_zero_876 : (|A₀| + 1) * (|h_arg_1873| + 1) ≠ 0 := by positivity
  have he1 : ε / (4 * (|h_arg_1873| + 1)) * (|h_arg_1873| + 1) = ε / 4 := by field_simp
  have intertwine_transformed_operator : ε / (4 * ((|A₀| + 1) * (|h_arg_1873| + 1))) * ((|A₀| + 1) * (|h_arg_1873| + 1)) = ε / 4 := by
    field_simp
  have h_lt_66 : 0 < ε / (4 * (|h_arg_1873| + 1)) := by positivity
  have h_lt_71 : 0 < ε / (4 * ((|A₀| + 1) * (|h_arg_1873| + 1))) := by positivity
  obtain ⟨h_arg_6590, h_ne_zero_104⟩ := hfb J d m _ hm h_lt_66
  obtain ⟨MultiplicativeBifiltration, hc⟩ := h_arg_10562 N₀ g _ h_lt_71
  refine ⟨(m : ℝ) * ((m : ℝ) - 1) / 2 * ε + ε * d + d * |MultiplicativeBifiltration| + d * |h_arg_6590|,
    h_arg_9463 * (|A₀| * |h_arg_1873| + |A₀| * d + d) + d * |MultiplicativeBifiltration|, ?_⟩
  intro F _ _ C S r hd hgen hlo_168 hS
  obtain ⟨z, G, mat_106, h_loc_19600⟩ := commuting_matrix_polynomial_relation F C S hd hgen hlo_168
  obtain ⟨K, _, _, _, _, j, P, h_mem_2460, h_loc_17065, hH, h_ne_zero_173, log_height_rat_cast_le_1⟩ := h_exists_155 F C n z G mat_106
  have hg' : prime_matrix_condition_of_siegel_geometry base_field K = g := h_loc_17065.trans hgen
  obtain ⟨Y, s, b, V, hex_100, h_arg_7592, h_arg_1146, hvol⟩ := h_ne_zero_104 F K P hd hg'
  have h_loc_23447 : P.cartier_image_condition F Y.x := hex_100.rat
  have hcmp := hc F K C j h_mem_2460 n P Y s b V log_height_rat_cast_le_1 hex_100 h_arg_1146
  have hg2 : 2 ≤ prime_matrix_condition_of_siegel_geometry base_field K := hg' ▸ hg
  have h_loc_10630 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_loc_21383 : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact Real.log_intCast_nonneg _
  obtain ⟨R, h_loc_10868, h_mem_1901⟩ := exists_finsupp_finite_place_exponents S fun l => r l + ε
  have h_le_7125 : ∀ l, rational_functional_bound P Y g l J (R l) := fun l => by
    have link := fun s h => hg' ▸ h_loc_6968 F K C j h_mem_2460 n P Y l s hg2 log_height_rat_cast_le_1 h_loc_23447 h
    rw [h_loc_10868]
    split_ifs with hl
    · rcases hS _ hl with h | ⟨s, hs, h⟩
      · exact .inl (by linarith)
      · obtain ⟨ν, m, h1, h2, h3, h4⟩ := link s hs
        obtain ⟨κ, rfl, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := blo_104 ν m s h1 h2 h3
        exact .inr ⟨κ, absolute_value_bound_antitone h4 mul_106, by linarith⟩
    · obtain ⟨ν, m, -, h2, h3, h4⟩ := link _ (threshold_of_scheme_condition (h_le_4422 F C _ (dedekind_scheme_property.valuation_subring_ne_top _) (hlo_168 _ hl)))
      exact rational_functional_bound_zero J h4 h2 (by simpa using h3)
  have hQ : finrank ℚ F * P.H ≤ |h_arg_1873| * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)| + 1) := by
    unfold SmoothCurve_1.bound at h_loc_19600
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self h_arg_1873) hL
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self h_arg_1873) hD
    have h3 := le_abs_self h_arg_1873
    linarith
  have hb := h_arg_7592.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have analytic_polynomial_condition_of_special_linear : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  refine ⟨_, ?_, fun h hh => sub_le_iff_le_add.2 (hcmp h hh), ?_⟩
  · have c1 := mul_le_mul_of_nonneg_left (h_loc_16502 K Y s b V hex_100.branch (by
      have := hex_100.le
      have := Nat.mul_le_mul (show s ≤ N₀ by omega) (show finrank_adjoin_le_card_of_galois_labels Y ≤ N₀ by omega)
      rw [Data_1.InvariantPairApproximation]
      nlinarith) h_arg_1146) h_loc_10630.le
    have c2 := mul_le_mul_of_nonneg_left hb h_loc_10630.le
    have curve_point_vanishing_of_fiber_hypotheses := mul_le_mul_of_nonneg_left hQ (abs_nonneg A₀)
    have integer_ring_criterion_of_saturation := mul_le_mul_of_nonneg_left h_loc_21383 (abs_nonneg A₀)
    have curve_point_bound_of_auxiliary_bounds : h_arg_9463 * (finrank ℚ F * (ht b + 1)) ≤ h_arg_9463 * (|A₀| * (|h_arg_1873| * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) +
        Real.log |(discr F : ℝ)| + 1)) + |A₀| * d + d) := mul_le_mul_of_nonneg_left (by linarith) h_arg_8767
    have valuation_extension_of_approximation := mul_le_mul h_loc_21383 (neg_le_abs MultiplicativeBifiltration)
    have polynomial_reduction_of_finite_count := (mul_le_mul_of_nonneg_left (neg_le_abs MultiplicativeBifiltration) h_loc_10630.le).trans (mul_le_mul_of_nonneg_right h_loc_21383 (abs_nonneg _))
    have polynomial_criterion_of_valuation_bounds := mul_nonneg h_loc_10630.le (mul_nonneg h_lt_71.le analytic_polynomial_condition_of_special_linear)
    linarith
  intro E _ _ _ C' p hp
  have : Algebra.IsAlgebraic ℚ E := NumberField.isAlgebraic E
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let φ : E →ₐ[F] base_field := IsAlgClosed.lift
  let _ : Algebra E base_field := φ.toRingHom.toAlgebra
  have hcomp : ∀ a : F, up (algebraMap F E a) = up a := fun a => φ.commutes a
  obtain ⟨j', h_arg_9703, h_loc_14826⟩ := h_arg_3723 F K C j h_mem_2460 n P log_height_rat_cast_le_1 E C' p hcomp hp
  have h_loc_14688 : ∀ y, P.cartier_image_condition F y → P.cartier_image_condition E y := fun y hy γ _ => hy γ fun a => γ.commutes a
  have h_le_4490 : ∀ y, P.cartier_image_condition F y → y ∈ Set.range j' := fun y hy => (h_loc_14826 y).1 (h_loc_14688 y hy)
  refine (h_loc_8922 E K C' j' h_arg_9703 Y m _ (h_le_4490 _ h_loc_23447) (by omega)).2 ?_
  intro N f γ γ' hF
  have hIn : GeneratedFunctionAlgebra F ≤ GeneratedFunctionAlgebra E := by
    rintro _ ⟨c, rfl⟩
    exact ⟨algebraMap F E c, hcomp c⟩
  have hN : valued_extension_condition.LocalBasisConditions P Y m f γ γ' := by
    refine ⟨fun v => ⟨(hF.inf v).1, fun i σ hσ => ?_⟩,
      fun v => ⟨(hF.fin v).1, fun i v' V hv' hV => ?_⟩, hF.unit⟩
    · exact (h_loc_20310 E K C' j' h_arg_9703 F n P Y σ m h_le_4490 h_loc_23447 _
        (dedekind_scheme_property.sum_mem_pow_bound C' j' h_arg_9703 _ _ hF.mem) ((hF.inf v).2 i σ hσ)).1 hm
    · obtain ⟨c, hc, u, -, he⟩ := (hF.fin v).2 i v' V hv' hV
      exact ⟨c, hc, u, he⟩
  have wed_100 := hvol E R N f γ γ' hIn h_le_7125 hF.basis.1 hF.basis.2 hN
  have hEF : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have h_loc_6888 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hc1 : (1 : ℝ) ≤ m * (m - 1) / 2 := by nlinarith
  refine dedekind_scheme_property.eval_weighted_homogeneous_scale wed_100 hEF (Nat.cast_nonneg _) ?_
  refine dedekind_scheme_property.app_100 hc1 hε hL hD h_loc_10630 h_loc_21383 (abs_nonneg _) (abs_nonneg _) he1 intertwine_transformed_operator
    h_lt_66.le h_lt_71.le hQ hb (sub_add_cancel _ _).ge h_mem_1901.le ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem log_abs_discriminant_nonneg_1 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  rw [← Int.cast_abs]
  exact Real.log_intCast_nonneg _

theorem height_one_of_field_condition (h : curve_estimate_shift_by_log_norms) (hF : number_field_ideal_condition_16) : weighted_log_norm_discriminant_estimate := by
  intro g d m ε hg hm hε
  obtain ⟨B, h⟩ := h g d hg
  obtain ⟨A, A', h⟩ := h m (ε / 2) hm (half_pos hε)
  refine ⟨A, fun F _ _ C S r hd hgen hlo_168 hS => ?_⟩
  obtain ⟨V, -, h1, h2⟩ := h F C S r hd hgen hlo_168 hS
  have e1 : V ≤ residue_degree_eq_finrank_of_surjective C 1 := le_csInf (hF F C 1 (hgen ▸ hg) one_pos).1 h1
  have e2 : residue_degree_eq_finrank_of_surjective C m ≤ _ := csInf_le (hF F C m (hgen ▸ hg) (by omega)).2 h2
  have h_loc_6888 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have spe_100 := mul_nonneg (show (0 : ℝ) ≤ m * (m - 1) / 2 by nlinarith) (mul_nonneg (half_pos hε).le (log_abs_discriminant_nonneg_1 F))
  rw [mul_div_cancel₀ _ two_ne_zero] at e2
  linarith

theorem height_one_bound_of_local_bound (h : curve_estimate_shift_by_log_norms) : dedekind_field_condition_6 := by
  intro g d ε hg hε
  obtain ⟨B, h⟩ := h g d hg
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (B / (ε / 2))
  refine ⟨m₀ + 2, fun m hm => ?_⟩
  obtain ⟨A, A', h⟩ := h m (ε / 4) (by omega) (by positivity)
  refine ⟨A + A', fun F E _ _ _ _ _ C C' p S r hd hgen hp hlo_168 hS n t s γ γ' a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack => ?_⟩
  obtain ⟨V, h1, -, h2⟩ := h F C S r hd hgen hlo_168 hS
  refine (h2 E C' p hp n t s γ γ' a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have dot_product_singleton_words : (m₀ + 2 : ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (0 : ℝ) ≤ m₀ := m₀.cast_nonneg
  have hD := log_abs_discriminant_nonneg_1 F
  have hL : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hR : 0 ≤ ∑ l ∈ S, r l * Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun l hl => mul_nonneg
    ((hS l hl).elim (fun h => by linarith) fun ⟨s, h, h'⟩ => (weighted_product_nonneg hg (valuation_threshold_nonneg h)).trans h')
    (Real.log_natCast_nonneg _)
  simp only [add_mul _ _ (Real.log (Ideal.absNorm _)), Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [div_le_iff₀ (half_pos hε)] at hm₀
  have evr_100 : B ≤ m ^ 2 / 2 * (ε / 2) := hm₀.trans (mul_le_mul_of_nonneg_right (by nlinarith) (half_pos hε).le)
  have blm_100 := mul_le_mul_of_nonneg_right evr_100 (add_nonneg hL hD)
  have def_100 := mul_nonneg (show (0 : ℝ) ≤ m / 2 by positivity) (add_nonneg (add_nonneg hR (mul_nonneg (half_pos hε).le hL))
    (mul_nonneg (show (0 : ℝ) ≤ 2 * g - 2 + ε / 4 by linarith) hD))
  have par_102 := mul_nonneg (sq_nonneg (m : ℝ)) (mul_nonneg hε.le hD)
  linarith

theorem height_one_transfer (h : dedekind_field_condition_6) : vojta_point_inequality := fun g d ε hg hε => (h g d ε hg hε).imp fun _ h m hm =>
  (h m hm).imp fun _ h F E _ _ _ _ _ C C' p S r hd hgen hp hlo_168 hS => h F E C C' p S (fun l => r l) hd hgen hp hlo_168
    fun l hl => (hS l hl).imp (fun h => by
      have : (2 * g : ℝ) ≤ r l + 2 := by exact_mod_cast (by omega : 2 * g ≤ r l + 2)
      linarith) fun ⟨ν, h, h'⟩ => ⟨ν, threshold_of_scheme_condition h, (le_three_mul_of_two_le_genus hg _).trans (by exact_mod_cast h')⟩

end w_arith.ValuedFieldExtensions_5.ConePolynomialSystem
