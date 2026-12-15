module
public import P.WeightedFiltrationOfAbsoluteValue_M16056
public import P.StandardMonomialFamily_M01572
import P.QuotOfSizeMono_M60196
import P.ReducedPeriodMatrixLogBound_M07837
import P.PeriodMatrixBoundOfBombieriLang_M41812

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel Finset
  Corollaries_1.Curves_1.ArithmeticSpecialization_3

private theorem height_parameter_estimate {T₀ T a valuation_intertwining_error_le C Hc ℓ κ H₀ H E RationalMatrixFamilyBounds ProjectiveBoxChart transfer_of_algebraic_independent_images : ℝ}
    (hT₀ : 1 ≤ T₀) (h_loc_10516 : T₀ ≤ T) (ha : a ≤ T₀) (h_loc_1679 : 0 ≤ valuation_intertwining_error_le) (h_loc_10337 : valuation_intertwining_error_le ≤ T₀) (analytic_geometry : 0 ≤ C)
    (hC : C ≤ 2 * T₀ ^ 2) (h_le_4751 : 0 ≤ Hc) (h_loc_1738 : Hc ≤ 4 * T₀ ^ 2 * (1 + H)) (h_ne_zero_134 : 0 ≤ ℓ) (hℓ : ℓ ≤ T)
    (hκ : κ ≤ 8 * T₀ ^ 4) (h_loc_107 : 0 ≤ H₀) (hH : 0 ≤ H) (hE : 0 ≤ E) (hk : 1 ≤ transfer_of_algebraic_independent_images)
    (h_loc_21703 : 1000 * T₀ ^ 10 ≤ RationalMatrixFamilyBounds) (h_loc_21788 : 1000 * T ^ 10 ≤ ProjectiveBoxChart) :
    a * (1 + H₀ + (E + valuation_intertwining_error_le * (C * Hc / transfer_of_algebraic_independent_images + 2 * ℓ))) ≤ RationalMatrixFamilyBounds * (1 + H₀ + E + H / transfer_of_algebraic_independent_images) + ProjectiveBoxChart ∧
      κ * (E + (C * Hc / transfer_of_algebraic_independent_images + 2 * ℓ)) ≤ RationalMatrixFamilyBounds * (E + H / transfer_of_algebraic_independent_images) + ProjectiveBoxChart := by
  have matrix_comparison_of_local_data : 0 < transfer_of_algebraic_independent_images := by linarith
  have hh' : 0 ≤ H / transfer_of_algebraic_independent_images := div_nonneg hH matrix_comparison_of_local_data.le
  have h_loc_12961 : 1 / transfer_of_algebraic_independent_images ≤ 1 := by rw [div_le_one matrix_comparison_of_local_data]; exact hk
  have h_le_4363 : 0 ≤ 1 / transfer_of_algebraic_independent_images := by positivity
  have adj_101 : 0 ≤ T₀ := by linarith
  have h_loc_15655 : C * Hc ≤ 8 * T₀ ^ 4 * (1 + H) := by
    calc C * Hc ≤ (2 * T₀ ^ 2) * (4 * T₀ ^ 2 * (1 + H)) := mul_le_mul hC h_loc_1738 h_le_4751 (by positivity)
      _ = 8 * T₀ ^ 4 * (1 + H) := by ring
  have h_loc_24386 : 0 ≤ C * Hc / transfer_of_algebraic_independent_images := by positivity
  have hX : C * Hc / transfer_of_algebraic_independent_images ≤ 8 * T₀ ^ 4 * (1 + H / transfer_of_algebraic_independent_images) := by
    calc C * Hc / transfer_of_algebraic_independent_images ≤ 8 * T₀ ^ 4 * (1 + H) / transfer_of_algebraic_independent_images := div_le_div_of_nonneg_right h_loc_15655 matrix_comparison_of_local_data.le
      _ = 8 * T₀ ^ 4 * (1 / transfer_of_algebraic_independent_images + H / transfer_of_algebraic_independent_images) := by ring
      _ ≤ 8 * T₀ ^ 4 * (1 + H / transfer_of_algebraic_independent_images) := by gcongr
  have integral_base_eq : T₀ ^ 4 ≤ T₀ ^ 10 := pow_le_pow_right₀ hT₀ (by norm_num)
  have matrix_submodule_eq : T₀ ^ 6 ≤ T₀ ^ 10 := pow_le_pow_right₀ hT₀ (by norm_num)
  have h_loc_20097 : T₀ ^ 8 ≤ T₀ ^ 10 := pow_le_pow_right₀ hT₀ (by norm_num)
  have pol_110 : T₀ ≤ T₀ ^ 10 := by simpa using pow_le_pow_right₀ hT₀ (show 1 ≤ 10 by norm_num)
  have h_le_4291 : 1 ≤ T := hT₀.trans h_loc_10516
  have h_mem_894 : T ^ 5 ≤ T ^ 10 := pow_le_pow_right₀ h_le_4291 (by norm_num)
  have h_le_5653 : T₀ ^ 4 * T ≤ T ^ 5 := by
    calc T₀ ^ 4 * T ≤ T ^ 4 * T := by gcongr
      _ = T ^ 5 := by ring
  have h_le_7515 : T₀ ^ 2 * T ≤ T ^ 5 := by
    calc T₀ ^ 2 * T ≤ T ^ 2 * T := by gcongr
      _ = T ^ 3 := by ring
      _ ≤ T ^ 5 := pow_le_pow_right₀ h_le_4291 (by norm_num)
  have h_ne_zero_1243 : 0 ≤ T ^ 10 := by positivity
  constructor
  · have hQ : 0 ≤ 1 + H₀ + E + H / transfer_of_algebraic_independent_images := by positivity
    have hinner : 1 + H₀ + (E + valuation_intertwining_error_le * (C * Hc / transfer_of_algebraic_independent_images + 2 * ℓ)) ≤
        (1 + H₀ + E) + T₀ * (8 * T₀ ^ 4 * (1      + H / transfer_of_algebraic_independent_images)) + 2 * T₀ * T := by
      have : valuation_intertwining_error_le * (C * Hc / transfer_of_algebraic_independent_images + 2 * ℓ) ≤ T₀ * (8 * T₀ ^ 4 * (1 + H / transfer_of_algebraic_independent_images) + 2 * T) :=
        mul_le_mul h_loc_10337 (by linarith) (by positivity) adj_101
      linarith
    have h_loc_2407 : 0 ≤ 1 + H₀ + (E + valuation_intertwining_error_le * (C * Hc / transfer_of_algebraic_independent_images + 2 * ℓ)) := by positivity
    calc a * (1 + H₀ + (E + valuation_intertwining_error_le * (C * Hc / transfer_of_algebraic_independent_images + 2 * ℓ)))
        ≤ T₀ * ((1 + H₀ + E) + T₀ * (8 * T₀ ^     4 * (1 + H / transfer_of_algebraic_independent_images)) + 2 * T₀ * T) :=
          mul_le_mul ha hinner h_loc_2407 adj_101
      _ = T₀ * (1 + H₀ + E) + 8 * T₀ ^ 6 * (1     + H / transfer_of_algebraic_independent_images) + 2 * (T₀ ^ 2 * T) := by ring
      _ ≤ 9 * T₀ ^ 10 * (1 + H₀ + E + H / transfer_of_algebraic_independent_images) + 2 * T ^ 5 := by
          have e1 : T₀ * (1 + H₀ + E) ≤ T₀ ^      10 * (1 + H₀ + E + H / transfer_of_algebraic_independent_images) :=
            mul_le_mul pol_110 (by linarith) (by  positivity) (by positivity)
          have e2 : 8 * T₀ ^ 6 * (1 + H / transfer_of_algebraic_independent_images) ≤ 8 * T₀ ^ 10 * (1 + H₀ + E + H / transfer_of_algebraic_independent_images) := by
            have : 1 + H / transfer_of_algebraic_independent_images ≤ 1 + H₀ + E + H / transfer_of_algebraic_independent_images := by linarith
            have := mul_le_mul matrix_submodule_eq this (by positivity) (by positivity)
            linarith
          linarith
      _ ≤ RationalMatrixFamilyBounds * (1 + H₀ + E + H / transfer_of_algebraic_independent_images) + ProjectiveBoxChart := by
          have : 9 * T₀ ^ 10 ≤ RationalMatrixFamilyBounds := by linarith [pow_nonneg adj_101 10]
          have := mul_le_mul_of_nonneg_right      this hQ
          linarith
  · have hinner : E + (C * Hc / transfer_of_algebraic_independent_images + 2 * ℓ) ≤ E + 8 * T₀ ^ 4 * (1 + H / transfer_of_algebraic_independent_images) + 2 * T := by linarith
    have h_loc_2407 : 0 ≤ E + (C * Hc / transfer_of_algebraic_independent_images + 2 * ℓ) := by positivity
    calc κ * (E + (C * Hc / transfer_of_algebraic_independent_images + 2 * ℓ)) ≤ 8 * T₀ ^ 4 * (E + 8 * T₀ ^ 4 * (1 + H / transfer_of_algebraic_independent_images) + 2 * T) :=
          mul_le_mul hκ hinner h_loc_2407 (by positivity)
      _ = 8 * T₀ ^ 4 * E + 64 * T₀ ^ 8 * (H / transfer_of_algebraic_independent_images) + (64 * T₀ ^ 8 + 16 * (T₀ ^ 4 * T)) := by     ring
      _ ≤ RationalMatrixFamilyBounds * (E + H / transfer_of_algebraic_independent_images) + ProjectiveBoxChart := by
          have e1 : 8 * T₀ ^ 4 * E ≤ RationalMatrixFamilyBounds * E := by
            apply mul_le_mul_of_nonneg_right _ hE; linarith [pow_nonneg adj_101 10]
          have e2 : 64 * T₀ ^ 8 * (H / transfer_of_algebraic_independent_images) ≤ RationalMatrixFamilyBounds * (H / transfer_of_algebraic_independent_images) := by
            apply mul_le_mul_of_nonneg_right _ hh'; linarith [pow_nonneg adj_101 10]
          have spe_100 : 64 * T₀ ^ 8 + 16 * (T₀ ^ 4 * T) ≤ ProjectiveBoxChart := by
            have : T₀ ^ 8 ≤ T ^ 10 := h_loc_20097.trans (pow_le_pow_left₀ adj_101 h_loc_10516 10)
            linarith
          linarith

private theorem exponential_error_bound_1 (valuation_intertwining_error_le I : ℕ) : extension_degree_bound_of_functions valuation_intertwining_error_le I ≤ 10 ^ 6 * (1 + I * 2 ^ I) * (valuation_intertwining_error_le + 1) ^ 2 := by
  unfold extension_degree_bound_of_functions
  have h1 : (0 : ℝ) ≤ 1 + I * 2 ^ I := by positivity
  have h2 : (1 : ℝ) ≤ valuation_intertwining_error_le + 1 := by linarith [(Nat.cast_nonneg valuation_intertwining_error_le : (0 : ℝ) ≤ valuation_intertwining_error_le)]
  have h3 : (valuation_intertwining_error_le + 1 : ℝ) ≤ (valuation_intertwining_error_le + 1) ^ 2 := by nlinarith
  calc (100 : ℝ) * (1 + I * 2 ^ I) * (valuation_intertwining_error_le + 1) ≤ 10 ^ 6 * (1 + I * 2 ^ I) * (valuation_intertwining_error_le + 1) := by gcongr; norm_num
    _ ≤ 10 ^ 6 * (1 + I * 2 ^ I) * (valuation_intertwining_error_le + 1) ^ 2 := by gcongr

private theorem height_nonneg_9 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

private theorem bivariate_height_nonneg_4 {F : Type} [Field F] [NumberField F] (G : F[X][X]) : 0 ≤ height_1 G :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => height_nonneg_9 _

set_option maxHeartbeats 4000000 in
theorem number_field_absolute_value_estimate_4 : local_height_bound_2 := by
  intro hpf h_le_5527 h_loc_12721 h_le_7000 h_arg_2092 h_loc_17444 h_arg_12182 h_arg_10399 hgauge h_arg_9422 h_arg_6871 h_arg_7637
    hbl h_ne_zero_17 hpe hee core_of_structural_hypotheses pairing_sub_left hgd h_loc_6259 hgs mem_bot_of_is_algebraic h_arg_7465 G G' blo_104 hrep hcov exists_bounded_lattice_generators_1 hfh h_loc_6867 h_le_2620
  classical
  have h_le_8207 : Lift G G^[99] := ⟨blo_104.1, fun _ => le_rfl⟩
  have hlo_122 := h_arg_9422 hbl h_arg_7465 h_ne_zero_17 hgd h_loc_6259 G G^[99] h_le_8207 hrep
  have h_loc_10181 := h_arg_6871 hgauge h_le_5527 hbl hpe hee core_of_structural_hypotheses pairing_sub_left hgd hgs mem_bot_of_is_algebraic G G^[99] h_le_8207 hrep hcov exists_bounded_lattice_generators_1 hfh h_loc_6867 h_le_2620
  have hei_109 := h_arg_7637 hbl h_ne_zero_17 pairing_sub_left G G^[99] h_le_8207 hrep hcov
  intro F K _ _ _ _ 𝓑 P₀ y g k H₀ H q M _ _ P j o a₀ a₁ log_height_le_of_size_bound h_loc_20275 hq h_loc_15324 hM ho ha
  have hI2 : 2 ≤ Fintype.card 𝓑.sta_100 := Fintype.one_lt_card_iff.2 ⟨a₀, a₁, ha⟩
  have hgen : 2 ≤ prime_matrix_condition_of_siegel_geometry F K := by rw [(pairing_sub_left F K 𝓑).2.2.2.1 log_height_le_of_size_bound.smooth]; exact hI2
  have hg2 : 2 ≤ g := hI2.trans log_height_le_of_size_bound.card_le
  have h_loc_107 : 0 ≤ H₀ := (bivariate_height_nonneg_4 P₀).trans log_height_le_of_size_bound.height_le
  have hH : 0 ≤ H := h_loc_107.trans h_loc_20275
  have h_le_7478 : g ≤ G^[99] g := ((hbl G blo_104.1).2.2.2.1 0 99 g g (by norm_num) le_rfl)
  obtain ⟨n₁, Φ₁, h_arg_651, B₁, hn₁, hΦ₁, h_arg_13806, hB₁, h_mem_328⟩ :=
    hlo_122 F K 𝓑 P₀ y g H₀ H q M P j o a₀ a₁ log_height_le_of_size_bound h_loc_20275 hq h_loc_15324 hM ho ha
  obtain ⟨n₂, Φ₂, Λ, h_arg_438, Sc, h_arg_1553, h, r, N, B₂, hn₂, hΦ₂, h_cont_85, hΛ, h_arg_10553, h_arg_6617, h_arg_5929, h_arg_7028, hh,
    hr, lie_103, hN, hB₂, hch⟩ := h_loc_10181 F K 𝓑 P₀ y g k H₀ H q M P j log_height_le_of_size_bound h_loc_20275 hq h_loc_15324 ⟨a₀⟩ hM
  obtain ⟨h_loc_11587, S₀, B₃, h_arg_13765, h_mem_2376, h_loc_5334, h_loc_708, hlo⟩ := hei_109 F K 𝓑 P₀ y g H₀ log_height_le_of_size_bound hgen
  obtain ⟨h_arg_5302, valuation_tuple_equivalent, h_arg_927, h_arg_37, h_loc_24510, h_le_1258⟩ := hcov F K 𝓑 P₀ y g H₀ log_height_le_of_size_bound
  have h_exists_57 : ∀ f ∈ Λ, ∃ ProductCoordinateModel : Set (poi_100 F K), ProductCoordinateModel.encard ≤ G (G^[99] g) ∧ ∀ O ∉ ProductCoordinateModel,
      ht (value_1 O f) ≤ G (G^[99] g) * (1 + G^[99] g * (1 + H) + ht (value_1 O 𝓑.t) + ht (value_1 O y)) :=
    fun f hf => (enlarge_size_bound hrep log_height_le_of_size_bound h_le_7478 (by
      have h1 : (1 : ℝ) ≤ (G^[99] g : ℝ) := by exact_mod_cast (show 1 ≤ G^[99] g by omega)
      nlinarith) (hΛ f hf).2).2
  choose! h_arg_3819 h_arg_7867 h_arg_8110 using h_exists_57
  set h_loc_24292 : Finset K := insert 𝓑.t h_arg_5302 with h_arg_2111
  set h_loc_7724 : Finset K := (h_loc_11587 ∪ h_loc_24292) ∪ (h_loc_11587 ∪ h_loc_24292).image 𝓑.D with h_loc_20096
  set Ψ : Finset K := (Finset.univ.image 𝓑.s ∪ Finset.univ.image fun a => 𝓑.D (𝓑.s a)) ∪ h_loc_7724 with hΨ
  set Φ : Fin (n₁ + n₂ + Ψ.card) → K :=
    Fin.append (Fin.append Φ₁ Φ₂) fun i => (Ψ.equivFin.symm i : K) with hΦ
  have h_le_1160 : ∀ f, Φ (Fin.castAdd Ψ.card (Fin.castAdd n₂ f)) = Φ₁ f := fun f => by simp [hΦ]
  have h_loc_13548 : ∀ f, Φ (Fin.castAdd Ψ.card (Fin.natAdd n₁ f)) = Φ₂ f := fun f => by simp [hΦ]
  have h_loc_17724 : ∀ f (hf : f ∈ Ψ), Φ (Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨f, hf⟩)) = f := fun f hf => by simp [hΦ]
  have h_ne_zero_735 : ∀ i, ∀ u ∈ h_arg_1553 i, u ∈ P.fg_adjoin_and_is_transcendence_basis (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0 :=
    fun i u hu => ⟨IntermediateField.adjoin.mono _ _ _ (Set.biUnion_subset_biUnion_left (by simp))
      (h_arg_7028 i u hu).2.2, (h_arg_10553 _ (h_arg_7028 i u hu).2.1).1⟩
  have h_ne_zero_241 : ∀ u ∈ h_loc_24292, 𝓑.D u ≠ 0 := fun u hu => by
    rcases Finset.mem_insert.1 hu with rfl | hu
    · rw [𝓑.derivation_eq]; exact one_ne_zero
    · exact (h_arg_37 u hu).1
  obtain ⟨Ξ, h_arg_3910, hT, hT', hsub, hdiff, log_height_rat_cast_le_1, h_loc_17060⟩ := h_arg_10399 h_loc_6259 F K log_height_le_of_size_bound.has_100 𝓑 log_height_le_of_size_bound.smooth M P j o a₀ a₁ ho
    ha h_arg_1553 h_loc_11587 h_loc_24292 h_ne_zero_735 (fun u hu => (h_mem_2376 u hu).1) h_ne_zero_241
  set dt : P.L := (Matrix.of fun b c => exi_110 P (.inr (j c)) b).det with hdt
  set U : Finset P.L :=
    ((Finset.univ ×ˢ h_loc_7724).image fun p : M × K => P.x (.inr p.1) p.2) ∪
    ((Finset.univ.filter fun p : M × M => p.1 ≠ p.2).image fun p =>
      P.x (.inr p.1) 𝓑.t - P.x (.inr p.2) 𝓑.t) ∪ {1, dt} ∪
    ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i => tangent_minor_cross_identity P j o a₀ a₁ i) ∪
    ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i =>
      P.pd (.inr i) (tangent_minor_cross_identity P j o a₀ a₁ i)) ∪
    ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i => finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i) ∪
    ((Finset.univ ×ˢ Finset.univ.filter fun i => i ∉ Set.range j).image fun p : 𝓑.sta_100 × M =>
      dual_number_eval_1 P j p.1 p.2) with hU
  set 𝒰 : Finset P.L := h_arg_651 ∪ h_arg_438 ∪ U with h𝒰
  set S : Finset F := Sc ∪ valuation_tuple_equivalent ∪ S₀ ∪ {(N : F)} with hS
  set B : Set (poi_100 F K) := B₁ ∪ B₂ ∪ B₃ ∪ ⋃ f ∈ Λ, h_arg_3819 f with hB
  have hme_110 : ∀ i, ∀ f ∈ h_loc_7724, P.x (.inr i) f ∈ U := fun i f hf => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.2
      ⟨(i, f), Finset.mem_product.2 ⟨Finset.mem_univ _, hf⟩, rfl⟩))))))
  have h_loc_2730 : ∀ i l, i ≠ l → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ U := fun i l intermediate_valuation_condition_holds_2 => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2
      ⟨(i, l), Finset.mem_filter.2 ⟨Finset.mem_univ _, intermediate_valuation_condition_holds_2⟩, rfl⟩))))))
  have dedekind_valuation : (1 : P.L) ∈ U := by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simp)))))
  have h_loc_10601 : ∀ i ∉ insert o (Set.range j), tangent_minor_cross_identity P j o a₀ a₁ i ∈ U ∧ P.pd (.inr i) (tangent_minor_cross_identity P j o a₀ a₁ i) ∈ U :=
    fun i hi => by
    rw [hU]; simp only [Finset.mem_union]
    exact ⟨Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩)))), Or.inl (Or.inl (Or.inr (Finset.mem_image.2
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩)))⟩
  have h_mem_1301 : ∀ u ∈ U, u ∈ 𝒰 := fun u hu => by rw [h𝒰]; exact Finset.mem_union_right _ hu
  have h_mem_916 : ∀ u ∈ h_arg_438, u ∈ 𝒰 := fun u hu => by
    rw [h𝒰]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hu)
  have h_mem_1906 : ∀ i, ∀ u, u ∈ Ξ i ∨ u ∈ h_arg_3910 i → u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰 := by
    intro i u hu
    rcases h_loc_17060 i u (Finset.mem_union.2 hu) with hc | ⟨f, hf, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨hi, rfl⟩
    · exact ⟨h_mem_916 _ (h_arg_7028 i u hc).1, h_mem_916 _ (h_arg_7028 i u hc).2.1⟩
    · refine ⟨h_mem_1301 _ (hme_110 i f (Finset.mem_union_left _ hf)), ?_⟩
      have hpd : P.pd (.inr i) (P.x (.inr i) f) = P.x (.inr i) (𝓑.D f) := by simp [P.partial_coordinate]
      rw [hpd]
      exact h_mem_1301 _ (hme_110 i _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf)))
    · refine ⟨h_mem_1301 _ (h_loc_2730 i l (Ne.symm hl)), ?_⟩
      have hpd : P.pd (.inr i) (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) = 1 := by
        simp [P.partial_coordinate, Ne.symm hl, 𝓑.derivation_eq]
      rw [hpd]
      exact h_mem_1301 _ dedekind_valuation
    · exact ⟨h_mem_1301 _ (h_loc_10601 i hi).1, h_mem_1301 _ (h_loc_10601 i hi).2⟩
  have h_le_4076 := ArithmeticSpecialization_3.period_matrix_bound_of_bombieri_lang hbl h_arg_7465 h_loc_6259 blo_104 hrep P j o a₀ a₁ log_height_le_of_size_bound h_loc_20275 hM ho ha hg2 h_loc_107 hH h_le_7478
    hn₁ hΦ₁ h_arg_13806 hB₁ hn₂ hΦ₂ h_cont_85 h_arg_10553 h_arg_6617 h_arg_5929 lie_103 hN hB₂ h_arg_13765 h_mem_2376 h_loc_5334 h_loc_708 h_arg_927 h_arg_37 h_loc_24510 h_arg_7867 hT hT' hdiff h_loc_7724 Ψ h_loc_20096 hΨ
    Φ h_le_1160 h_loc_13548 h_loc_17724 (fun f => by simp [hΦ]) U 𝒰 S B hU h𝒰 hS hB
  refine ⟨n₁ + n₂ + Ψ.card, Φ, 𝒰, S, Ξ, h_arg_3910, B, h_le_4076.1, h_le_4076.2.1, h_le_4076.2.2.1, h_le_4076.2.2.2.1, hT, hT',
    h_mem_1906, h_le_4076.2.2.2.2, ?_⟩
  intro x z E hE hx exi_115 hz hsF hsB
  have hxB : ∀ i, x i ∉ B₁ ∧ x i ∉ B₂ ∧ x i ∉ B₃ ∧ ∀ f ∈ Λ, x i ∉ h_arg_3819 f := fun i => by
    have h1 := (hx i).1
    rw [hB] at h1
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at h1
    exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, fun f hf => h1.2 f hf⟩
  have h_diff_47 : ∀ i f, Φ f ∈ (x i).1 := fun i f => (hx i).2.2 f
  have h_mem_1374 : ∀ i, ∀ f ∈ Ψ, f ∈ (x i).1 := fun i f hf => by rw [← h_loc_17724 f hf]; exact h_diff_47 i _
  have hmem : ∀ i, ∀ f ∈ (x i).1, P.x (.inr i) f ∈ z.A ∧ z.val (P.x (.inr i) f) = value_1 (x i) f :=
    fun i f hf => exi_115.mem (.inr i) f hf
  have h_analytic_18 : ∀ u, z.val u ≠ 0 → u ∈ z.A := fun u hu => by
    by_contra hn; exact hu (w_arith.tower_pairing_criterion.finite_feature_condition.NumberFieldAbsoluteValue_1.val_eq_zero_of_not_mem z hn)
  have h_loc_10578 : ∀ u ∈ U, z.val u ≠ 0 := fun u hu => hz u (h_mem_1301 u hu)
  have h_mem_1362 : ∀ f ∈ h_loc_7724, f ∈ Ψ := fun f hf => Finset.mem_union_right _ hf
  have h_mem_1771 : ∀ a, 𝓑.s a ∈ Ψ := fun a =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  have h_mem_2446 : ∀ a, 𝓑.D (𝓑.s a) ∈ Ψ := fun a =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, Finset.mem_univ a, rfl⟩))
  have h_mem_783 : ∀ u ∈ h_loc_24292, u ∈ h_loc_7724 ∧ 𝓑.D u ∈ h_loc_7724 := fun u hu =>
    ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hu),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hu))⟩
  have h_mem_1299 : ∀ u ∈ h_loc_11587, u ∈ h_loc_7724 ∧ 𝓑.D u ∈ h_loc_7724 := fun u hu =>
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hu),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hu))⟩
  have ev : ∀ i, ∀ f ∈ Ψ, value_1 (x i) f = z.val (P.x (.inr i) f) := fun i f hf =>
    (hmem i f (h_mem_1374 i f hf)).2.symm
  obtain ⟨dif_105, h_arg_13217, h_arg_12733⟩ := h_mem_328 x z
    (fun i => ⟨(hxB i).1, (hx i).2.1, fun f => by rw [← h_le_1160]; exact h_diff_47 i _⟩) exi_115
    (fun u hu => hz u (by rw [h𝒰]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hu)))
  obtain ⟨c, m, e, h_le_1069, h_ne_zero_1263⟩ := hch x z
    (fun i => ⟨(hxB i).2.1, (hx i).2.1, fun f => by rw [← h_loc_13548]; exact h_diff_47 i _⟩) exi_115
    (fun u hu => hz u (h_mem_916 u hu))
  set h_loc_17745 : Finset F := (Finset.univ ×ˢ Λ).image (fun p : M × K => value_1 (x p.1) p.2) with h_arg_1448
  set Hc : ℝ := G^[99] g * (1 + H) + G (G^[99] g) * (1 + G^[99] g * (1 + H) + 2 * H) with h_loc_1738
  have continuous_matrix_eq : (1 : ℝ) ≤ G^[99] g := by exact_mod_cast (show 1 ≤ G^[99] g by omega)
  have h_loc_17092 : (0 : ℝ) ≤ G (G^[99] g) := Nat.cast_nonneg _
  have h_le_4751 : 0 ≤ Hc := by rw [h_loc_1738]; positivity
  have h_le_563 : ∀ s ∈ Sc ∪ h_loc_17745, ht s ≤ Hc := by
    intro s hs
    rcases Finset.mem_union.1 hs with hs | hs
    · have h1 := (h_arg_5929 s hs).2
      have h2 : 0 ≤ (G (G^[99] g) : ℝ) * (1 + G^[99] g * (1 + H) + 2 * H) := by positivity
      rw [h_loc_1738]; linarith
    · obtain ⟨⟨i, f⟩, hp, rfl⟩ := Finset.mem_image.1 hs
      have hf : f ∈ Λ := (Finset.mem_product.1 hp).2
      have h1 := h_arg_8110 f hf (x i) ((hxB i).2.2.2 f hf)
      have mem_base_of_mem_dvr_localizations := ((hx i).2.1.2.2 𝓑.t (Or.inl rfl)).2
      have height_pair_one := ((hx i).2.1.2.2 y (Or.inr (Or.inl rfl))).2
      have h3 : (G (G^[99] g) : ℝ) * (1 + G^[99] g * (1 + H) + ht (value_1 (x i) 𝓑.t) + ht (value_1 (x i) y)) ≤
          G (G^[99] g) * (1 + G^[99] g * (1 + H) + 2 * H) := by
        apply mul_le_mul_of_nonneg_left _ h_loc_17092; linarith
      have h4 : 0 ≤ (G^[99] g : ℝ) * (1 + H) := by positivity
      rw [h_loc_1738]; linarith
  have hcov' : ∀ i (w : FinitePlace F), (∀ s ∈ S, w s = 1) → ∃ u ∈ h_loc_24292, w (z.val (P.x (.inr i) u)) = 1 ∧
      ∀ a b, w (z.val (exi_110 P (.inr i) a)) ≤ w (z.val (P.x (.inr i) (𝓑.D u))) ∧
        w (z.val (exi_110 P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
          z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (exi_110 P (.inr i) b)) ≤
            w (z.val (P.x (.inr i) (𝓑.D u))) ^ 3 := by
    intro i w hw
    have com_102 : ∀ u ∈ h_arg_5302, value_1 (x i) u ≠ 0 := fun u hu => by
      have hu1 := (h_mem_783 u (Finset.mem_insert_of_mem hu)).1
      rw [ev i u (h_mem_1362 u hu1)]; exact h_loc_10578 _ (hme_110 i u hu1)
    have h_mem_1609 : IsNonarchimedean (w.1 : AbsoluteValue F ℝ) := fun a b => FinitePlace.add_le w a b
    obtain ⟨u, hu, hu1, hab⟩ := ((h_le_1258 (x i) H (hx i).2.1 com_102) w.1).2 h_mem_1609
      (fun c hc => (hw c (by rw [hS]; simp [hc])).le)
    have hu' := h_mem_783 u (Finset.mem_insert_of_mem hu)
    refine ⟨u, Finset.mem_insert_of_mem hu, ?_, fun a b => ⟨?_, ?_⟩⟩
    · rw [← ev i u (h_mem_1362 u hu'.1)]; exact hu1
    · have h1 := (hab a b).1
      rw [ev i _ (h_mem_1771 a), ev i _ (h_mem_1362 _ hu'.2)] at h1
      exact h1
    · have h1 := (hab a b).2
      have m1 := (hmem i _ (h_mem_1374 i _ (h_mem_1771 a))).1
      have dot_product_singleton_words := (hmem i _ (h_mem_1374 i _ (h_mem_2446 b))).1
      have ad_cube_apply_eq_ad_apply := (hmem i _ (h_mem_1374 i _ (h_mem_1771 b))).1
      have number_field_polynomial_data_2 := (hmem i _ (h_mem_1374 i _ (h_mem_2446 a))).1
      have h_loc_23711 : 𝓑.s a * 𝓑.D (𝓑.s b) - 𝓑.s b * 𝓑.D (𝓑.s a) ∈ (x i).1 :=
        sub_mem (mul_mem (h_mem_1374 i _ (h_mem_1771 a)) (h_mem_1374 i _ (h_mem_2446 b)))
          (mul_mem (h_mem_1374 i _ (h_mem_1771 b)) (h_mem_1374 i _ (h_mem_2446 a)))
      have hW : value_1 (x i) (𝓑.s a * 𝓑.D (𝓑.s b) - 𝓑.s b * 𝓑.D (𝓑.s a)) =
          z.val (exi_110 P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
            z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (exi_110 P (.inr i) b) := by
        rw [← (hmem i _ h_loc_23711).2, map_sub, map_mul, map_mul,
          w_arith.tower_pairing_criterion.finite_feature_condition.NumberFieldAbsoluteValue_1.val_sub_1 z (z.A.mul_mem m1 dot_product_singleton_words) (z.A.mul_mem ad_cube_apply_eq_ad_apply number_field_polynomial_data_2),
          w_arith.tower_pairing_criterion.finite_feature_condition.NumberFieldAbsoluteValue_1.residue_congr_mul z m1 dot_product_singleton_words,
          w_arith.tower_pairing_criterion.finite_feature_condition.NumberFieldAbsoluteValue_1.residue_congr_mul z ad_cube_apply_eq_ad_apply number_field_polynomial_data_2]
        unfold exi_110; ring
      rw [hW, ev i _ (h_mem_1362 _ hu'.2)] at h1
      exact h1
  have h_mem_159 : ∀ i a, exi_110 P (.inr i) a ∈ z.A ∧ P.x (.inr i) (𝓑.D (𝓑.s a)) ∈ z.A := fun i a =>
    ⟨(hmem i _ (h_mem_1374 i _ (h_mem_1771 a))).1, (hmem i _ (h_mem_1374 i _ (h_mem_2446 a))).1⟩
  have h_loc_17645 : dt ∈ U := by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simp)))))
  have h_mem_2373 : dt ∈ z.A := h_analytic_18 _ (h_loc_10578 _ h_loc_17645)
  have h_mem_1774 : dt⁻¹ ∈ z.A := exi_115.inv _ h_mem_2373 (h_loc_10578 _ h_loc_17645)
  have hadj : ∀ a b, (Matrix.of fun b c => exi_110 P (.inr (j c)) b).adjugate a b ∈ z.A := by
    intro a b
    let A' : Matrix 𝓑.sta_100 𝓑.sta_100 z.A := fun b c => ⟨exi_110 P (.inr (j c)) b, (h_mem_159 (j c) b).1⟩
    have hA' : z.A.subtype.mapMatrix A' = Matrix.of fun b c => exi_110 P (.inr (j c)) b := by ext; rfl
    rw [← hA', ← RingHom.map_adjugate]
    exact (A'.adjugate a b).2
  have hdc : ∀ a b, complex_matrix_coefficient P j a b ∈ z.A := fun a b => by
    unfold complex_matrix_coefficient
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact z.A.mul_mem h_mem_1774 (hadj a b)
  have h_le_8462 : ∀ a, ∀ i ∉ Set.range j, dual_number_eval_1 P j a i ∈ U := fun a i hi => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inr (Finset.mem_image.2 ⟨(a, i), Finset.mem_product.2 ⟨Finset.mem_univ _,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩, rfl⟩)
  have hUS : ∀ i ∉ insert o (Set.range j), finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i ∈ U := fun i hi => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inr (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩))
  have hS0 : ∀ s ∈ S, s ≠ 0 := by
    intro s hs; rw [hS] at hs
    simp only [Finset.mem_union, Finset.mem_singleton] at hs
    rcases hs with ((hs | hs) | hs) | rfl
    · exact (h_arg_5929 s hs).1
    · exact (h_loc_24510 s hs).1
    · exact (h_loc_5334 s hs).1
    · exact Nat.cast_ne_zero.2 (by omega)
  obtain ⟨h_loc_13305, h_mem_588⟩ := reduced_period_matrix_log_bound hpf h_le_5527 h_loc_12721 h_le_7000 h_arg_2092 h_loc_17444 h_arg_12182 P j o a₀ a₁ k ho z S Sc h_loc_17745
    Ξ h_arg_3910 h_arg_1553 h_loc_24292 h_loc_11587 c h m e r N E Hc exi_115.const
    (fun i u hu => Finset.mem_inter.1 (hsub i (Finset.mem_union_left _ hu)))
    (fun i f hf => Finset.mem_inter.1 (hsub i (Finset.mem_union_right _
      (Finset.mem_map_of_mem _ (Finset.mem_union_right _ hf)))))
    (fun i f hf => (Finset.mem_inter.1 (hsub i (Finset.mem_union_right _
      (Finset.mem_map_of_mem _ (Finset.mem_union_left _ hf))))).1)
    hdiff log_height_rat_cast_le_1
    (fun i u hu => ⟨hz _ (h_mem_1906 i u (Finset.mem_union.1 hu)).1, hz _ (h_mem_1906 i u (Finset.mem_union.1 hu)).2⟩)
    h_mem_159 hdc (fun a i hi => h_loc_10578 _ (h_le_8462 a i hi)) (fun i => hz _ (h_mem_916 _ (hh i)))
    (fun i hi => h_loc_10578 _ (hUS i hi)) h_le_1069 hr lie_103 exi_115.inv (by rw [hS]; simp)
    ⟨𝓑.t, Finset.mem_insert_self _ _⟩ (fun s hs => by rw [hS]; simp [hs]) h_le_563 h_le_4751 hcov'
    (fun w μ hw hμ => ⟨fun ν hν hS' h_loc_20888 h_loc_5954 => (h_ne_zero_1263 w μ hw hμ).1 ν hν hS'
      (fun i f hf => h_loc_20888 _ (Finset.mem_image.2 ⟨(i, f), Finset.mem_product.2 ⟨Finset.mem_univ _, hf⟩, rfl⟩)) h_loc_5954,
      (h_ne_zero_1263 w μ hw hμ).2⟩) hE hsF hsB
  obtain ⟨h_loc_14671, h_arg_1934, h_arg_3381, -, h_arg_3592, h2g, h_loc_21788, h_loc_21703⟩ := iterate_growth_bounds_2 hbl blo_104 g k
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast lie_103
  have h_ne_zero_134 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hℓ : Real.log N ≤ G^[110] (g + k) := by
    have h1 : Real.log N ≤ Real.log ((2 : ℝ) ^ G^[99] (g + k)) :=
      Real.log_le_log (by linarith) (by exact_mod_cast hN)
    rw [Real.log_pow] at h1
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h3 : (G^[99] (g + k) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast h_loc_14671 99 (by norm_num) _ le_rfl
    have h4 : (0 : ℝ) ≤ G^[99] (g + k) := Nat.cast_nonneg _
    have h5 : (G^[99] (g + k) : ℝ) * Real.log 2 ≤ G^[99] (g + k) := mul_le_of_le_one_right h4 h2.le
    linarith
  have h_le_4243 : g ≤ G^[110] g := by simpa using h_arg_1934 0 (by norm_num) g le_rfl
  have h_le_8828 : (1 : ℝ) ≤ G^[110] g := by exact_mod_cast (show 1 ≤ G^[110] g by omega)
  have h_loc_1514 : (g : ℝ) ≤ G^[110] g := by exact_mod_cast h_le_4243
  have h_le_4992 : (G^[110] g : ℝ) ≤ (G^[110] g : ℝ) ^ 2 := by nlinarith
  have h_loc_8771 : (G^[110] g : ℝ) * G^[110] g = (G^[110] g : ℝ) ^ 2 := by ring
  have h_loc_10277 : (G^[99] g : ℝ) ≤ G^[110] g := by exact_mod_cast h_arg_1934 99 (by norm_num) g le_rfl
  have h_loc_24284 : (G (G^[99] g) : ℝ) ≤ G^[110] g := by
    have : G (G^[99] g) = G^[100] g := (Function.iterate_succ_apply' G 99 g).symm
    rw [this]; exact_mod_cast h_arg_1934 100 (by norm_num) g le_rfl
  have hMg : (Fintype.card M : ℝ) ≤ g := by exact_mod_cast hM
  have h_integrable_83 : (Fintype.card 𝓑.sta_100 : ℝ) ≤ g := by exact_mod_cast log_height_le_of_size_bound.card_le
  have hC : ((Sc.card : ℝ) + h_loc_17745.card) ≤ 2 * (G^[110] g : ℝ) ^ 2 := by
    have h1 : h_loc_17745.card ≤ Fintype.card M * Λ.card := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_univ]
    have h_loc_21736 : (h_loc_17745.card : ℝ) ≤ Fintype.card M * Λ.card := by exact_mod_cast h1
    have h2 : (Λ.card : ℝ) ≤ G^[99] g := by exact_mod_cast h_cont_85
    have h3 : (Sc.card : ℝ) ≤ G^[99] g := by exact_mod_cast h_arg_6617
    have h4 : (Fintype.card M : ℝ) * Λ.card ≤ G^[110] g * G^[110] g :=
      mul_le_mul (hMg.trans h_loc_1514) (h2.trans h_loc_10277) (Nat.cast_nonneg _) (by linarith)
    linarith
  have h_le_4716 : Hc ≤ 4 * (G^[110] g : ℝ) ^ 2 * (1 + H) := by
    rw [h_loc_1738]
    have h1 : (G^[99] g : ℝ) * (1 + H) ≤ G^[110] g * (1 + H) := mul_le_mul_of_nonneg_right h_loc_10277 (by linarith)
    have h2 : (G (G^[99] g) : ℝ) * (1 + G^[99] g * (1 + H) + 2 * H) ≤
        G^[110] g * (1 + G^[110] g * (1 + H) + 2 * H) :=
      mul_le_mul h_loc_24284 (by linarith) (by positivity) (by linarith)
    have e1 : (G^[110] g : ℝ) * (1 + H) ≤ (G^[110] g : ℝ) ^ 2 * (1 + H) :=
      mul_le_mul_of_nonneg_right h_le_4992 (by linarith)
    have e2 : (G^[110] g : ℝ) * (1 + G^[110] g * (1 + H) + 2 * H) =
        (G^[110] g : ℝ) ^ 2 * (1 + H) + G^[110] g * (1 + 2 * H) := by ring
    have spe_100 : (G^[110] g : ℝ) * (1 + 2 * H) ≤ 2 * ((G^[110] g : ℝ) ^ 2 * (1 + H)) := by
      have : (G^[110] g : ℝ) * (1 + 2 * H) ≤ 2 * ((G^[110] g : ℝ) * (1 + H)) := by nlinarith
      linarith
    linarith
  have hκ : extension_degree_bound_of_functions (Fintype.card M) (Fintype.card 𝓑.sta_100) ≤ 8 * (G^[110] g : ℝ) ^ 4 := by
    refine (exponential_error_bound_1 _ _).trans ?_
    have h_le_7161 : (10 : ℝ) ^ 6 * 2 ^ g ≤ G^[110] g := by exact_mod_cast h2g
    have hI2 : (2 : ℝ) ^ Fintype.card 𝓑.sta_100 ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) log_height_le_of_size_bound.card_le
    have hA : (10 : ℝ) ^ 6 * (1 + Fintype.card 𝓑.sta_100 * 2 ^ Fintype.card 𝓑.sta_100) ≤ 2 * (G^[110] g) ^ 2 := by
      have h1 : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
      have h3 : (Fintype.card 𝓑.sta_100 : ℝ) * 2 ^ Fintype.card 𝓑.sta_100 ≤ g * 2 ^ g :=
        mul_le_mul h_integrable_83 hI2 (by positivity) (Nat.cast_nonneg _)
      have h4 : (10 : ℝ) ^ 6 * (g * 2 ^ g) ≤ G^[110] g * G^[110] g := by
        have : (10 : ℝ) ^ 6 * (g * 2 ^ g) = g * (10 ^ 6 * 2 ^ g) := by ring
        rw [this]; exact mul_le_mul h_loc_1514 h_le_7161 (by positivity) (by linarith)
      have h5 : (10 : ℝ) ^ 6 ≤ 10 ^ 6 * 2 ^ g := le_mul_of_one_le_right (by norm_num) h1
      have abv_100 : (10 : ℝ) ^ 6 * (Fintype.card 𝓑.sta_100 * 2 ^ Fintype.card 𝓑.sta_100) ≤ 10 ^ 6 * (g * 2 ^ g) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
      have h7 : (10 : ℝ) ^ 6 * (1 + Fintype.card 𝓑.sta_100 * 2 ^ Fintype.card 𝓑.sta_100) =
        10 ^ 6 + 10 ^ 6 * (Fintype.card 𝓑.sta_100 * 2 ^ Fintype.card 𝓑.sta_100) := by ring
      linarith
    have hB : ((Fintype.card M : ℝ) + 1) ^ 2 ≤ 4 * (G^[110] g) ^ 2 := by
      have h1 : (Fintype.card M : ℝ) + 1 ≤ 2 * G^[110] g := by linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (2 * (G^[110] g : ℝ)) ^ 2 = 4 * (G^[110] g) ^ 2 := by ring
      linarith
    calc (10 : ℝ) ^ 6 * (1 + Fintype.card 𝓑.sta_100 * 2 ^ Fintype.card 𝓑.sta_100) * (Fintype.card M + 1) ^ 2
        ≤ (2 * (G^[110] g) ^ 2) * (4 * (G^[110] g) ^ 2) := mul_le_mul hA hB (by positivity) (by positivity)
      _ = 8 * (G^[110] g : ℝ) ^ 4 := by ring
  have val_151 : (1 : ℝ) ≤ k + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h_loc_22163 : 1000 * (G^[110] g : ℝ) ^ 10 ≤ G' g := by exact_mod_cast h_loc_21703
  have h_loc_20712 : 1000 * (G^[110] (g + k) : ℝ) ^ 10 ≤ G' (g + k) := by exact_mod_cast h_loc_21788
  have h_loc_15311 : (G^[110] g : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast h_arg_3381
  have h_le_3989 := fun κ (hκ' : κ ≤ 8 * (G^[110] g : ℝ) ^ 4) => height_parameter_estimate (T₀ := G^[110] g)
    (T := G^[110] (g + k)) (a := G^[99] g) (valuation_intertwining_error_le := Fintype.card M) (C := Sc.card + h_loc_17745.card) (Hc := Hc)
    (ℓ := Real.log N) (κ := κ) (H₀ := H₀) (H := H) (E := E) (RationalMatrixFamilyBounds := G' g) (ProjectiveBoxChart := G' (g + k)) (transfer_of_algebraic_independent_images := k + 1)
    h_le_8828 h_loc_15311 h_loc_10277 (Nat.cast_nonneg _) (hMg.trans h_loc_1514)
    (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hC h_le_4751 h_le_4716 h_ne_zero_134
    (by exact_mod_cast hℓ) hκ' h_loc_107 hH hE val_151 h_loc_22163 h_loc_20712
  refine ⟨fun i => ?_, dif_105, h_arg_13217, fun i hi => ⟨(h_arg_12733 i hi).1, (h_arg_12733 i hi).2.1, fun a => ?_,
    fun i' hi' => ⟨(h_arg_12733 i hi).2.2 i' hi', ?_⟩⟩⟩
  · have h_loc_24021 := hlo P.L (P.pd (.inr i)) (P.x (.inr i)) z (x i)
      (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) _ (hxB i).2.2.1 (hmem i) exi_115.const
      (fun f => w_arith.tower_pairing_criterion.finite_feature_condition.FiniteMatrixSums_4.pd_eval_inr P i f) exi_115.inv
      (fun u hu => ⟨h_mem_1374 i u (h_mem_1362 u (h_mem_1299 u hu).1), h_mem_1374 i _ (h_mem_1362 _ (h_mem_1299 u hu).2), by
        rw [ev i u (h_mem_1362 u (h_mem_1299 u hu).1)]; exact h_loc_10578 _ (hme_110 i u (h_mem_1299 u hu).1)⟩)
      (fun s hs => Finset.mem_map_of_mem _ (by rw [hS]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hs)))
      (add_nonneg hE (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (div_nonneg (mul_nonneg
        (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h_le_4751) (by linarith)) (by linarith)))) (h_loc_13305 i)
    have hy0 := height_nonneg_9 (value_1 (x i) y)
    have := (h_le_3989 _ hκ).1
    linarith
  · have h1 := (h_mem_588 i hi i hi).1 a
    have := (h_le_3989 _ hκ).2
    linarith
  · have h1 := (h_mem_588 i hi i' hi').2
    have := (h_le_3989 _ hκ).2
    linarith

end Corollaries_1.Curves_1
