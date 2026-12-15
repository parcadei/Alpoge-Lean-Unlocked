module
public import P.PrimePowerShiftEstimate_M74850
public import P.NonemptyClosedConvexClosedBall_M39319
public import P.FiniteCoordinateAction_M81204
public import P.SuccessiveMeasureBounds_M36440
public import P.LieRepresentationOfAdjointGeneration_M49111
public import P.ExistsCommonNumberField_M45846
public import P.SumFiltrationIncrementsCongr_M91076

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.PrimeMeasure_2
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 com_125

variable {p : ℕ} [Fact p.Prime]

theorem eq_of_residue_and_digit {n : ℕ} {x y : ZMod (p ^ (n + 1))}
    (hr : ((x.val : ℕ) : ZMod (p ^ n)) = ((y.val : ℕ) : ZMod (p ^ n)))
    (ht : (((x).val / p ^ n : ℕ) : ZMod p) = (((y).val / p ^ n : ℕ) : ZMod p)) : x = y := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hx : x.val < p ^ n * p := by rw [← pow_succ]; exact ZMod.val_lt x
  have hy : y.val < p ^ n * p := by rw [← pow_succ]; exact ZMod.val_lt y
  rw [ZMod.natCast_eq_natCast_iff'] at hr
  rw [ZMod.natCast_eq_natCast_iff'] at ht
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hx), Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hy)] at ht
  apply ZMod.val_injective
  rw [← Nat.div_add_mod x.val (p ^ n), ← Nat.div_add_mod y.val (p ^ n), ht, hr]

theorem cast_prime_power_eq {n : ℕ} (x : ZMod (p ^ (n + 1))) :
    ((x.val : ℕ) : ZMod (p ^ n)) = ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) x := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

def zmod_pair_shear_equiv (q : ℕ) (c : ZMod q) : ZMod q × ZMod q ≃ ZMod q × ZMod q where
  toFun z := (z.1 + c * z.2, z.2)
  invFun z := (z.1 - c * z.2, z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

theorem siegel_uniformization_unit_shear {q : ℕ} [NeZero q] {F₁ F₂ : characteristic_locus → ZMod q} (h : siegel_uniformization_1 (exi_114 F₁ F₂)) (c : ZMod q) :
    siegel_uniformization_1 (exi_114 (fun o => F₁ o + c * F₂ o) F₂) :=
  h.comp (uniform_fibers_of_equiv (zmod_pair_shear_equiv q c))


theorem cast_residue_digit_sum {n : ℕ} (x y : ZMod (p ^ (n + 1))) :
    (((x + (p : ZMod (p ^ (n + 1))) * y).val : ℕ) : ZMod (p ^ n)) =
      ((x.val : ℕ) : ZMod (p ^ n)) + (p : ZMod (p ^ n)) * ((y.val : ℕ) : ZMod (p ^ n)) := by
  rw [cast_prime_power_eq, cast_prime_power_eq x, cast_prime_power_eq y, map_add, map_mul, map_natCast]

theorem padic_condition_fst_equiv {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] (e : Γ ≃ Δ × Θ) :
    padic_coefficient_condition fun a => (e a).1 := by
  intro c
  have h₁ : Nat.card {a // (e a).1 = c} = Nat.card {x : Δ × Θ // x.1 = c} :=
    Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)
  have e₂ : {x : Δ × Θ // x.1 = c} ≃ Θ :=
    { toFun := fun x => x.1.2
      invFun := fun t => ⟨(c, t), rfl⟩
      left_inv := fun x => by
        obtain ⟨⟨a, b⟩, h⟩ := x
        simp only at h
        subst h
        rfl
      right_inv := fun _ => rfl }
  rw [h₁, Nat.card_congr e₂, Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_prod, mul_comm]

theorem uniform_residue_coordinate_change {n : ℕ} {ρ : Type} [Fintype ρ] (v : ZMod (p ^ n))
    {A B : characteristic_locus → ZMod (p ^ (n + 1))} {R R' : characteristic_locus → ρ} {h_arg_9710 h_arg_7136 : characteristic_locus → ZMod (p ^ n)}
    (hu : siegel_uniformization_1 fun o => (A o, B o, R o, R' o))
    (h₁ : ∀ o, (((A o).val : ℕ) : ZMod (p ^ n)) = h_arg_9710 o + v * h_arg_7136 o)
    (h₂ : ∀ o, (((B o).val : ℕ) : ZMod (p ^ n)) = h_arg_7136 o) :
    siegel_uniformization_1 fun o => ((h_arg_9710 o, h_arg_7136 o), (((((A o)).val / p ^ n : ℕ) : ZMod p), R o)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne'⟩
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne'⟩
  have : NeZero p := ⟨hp.ne'⟩
  let red : ZMod (p ^ (n + 1)) → ZMod (p ^ n) := fun x => ((x.val : ℕ) : ZMod (p ^ n))
  let g : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × ρ × ρ →
      ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ)) × (ZMod p × ρ) :=
    fun x => (((red x.1 - v * red x.2.1, red x.2.1), ((((x.1).val / p ^ n : ℕ) : ZMod p), x.2.2.1)),
      ((((x.2.1).val / p ^ n : ℕ) : ZMod p), x.2.2.2))
  have hinj : Function.Injective g := by
    rintro ⟨a, b, r, r'⟩ ⟨a', b', s, s'⟩ h
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨⟨⟨hA, hB⟩, global_bound_of_local_estimates, hr⟩, denominator_mul_height_le_prod, hr'⟩ := h
    have hA' : red a = red a' := by rw [hB] at hA; exact sub_left_injective hA
    have ha : a = a' := eq_of_residue_and_digit hA' global_bound_of_local_estimates
    have hb : b = b' := eq_of_residue_and_digit hB denominator_mul_height_le_prod
    rw [ha, hb, hr, hr']
  have hcard : Fintype.card (ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × ρ × ρ) =
      Fintype.card (((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ)) × (ZMod p × ρ)) := by
    simp only [Fintype.card_prod, ZMod.card, pow_succ]
    ring
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨hinj, hcard⟩)
  have hc := hu.comp (padic_condition_fst_equiv e)
  convert hc using 1
  funext o
  simp only [Function.comp_apply, e, Equiv.ofBijective_apply, g, red, h₁, h₂, add_sub_cancel_right]


theorem loc_of_observable_projection {Γ : Type} {L : characteristic_locus → Γ} {I : Finset prime_measure_index} (h : observable_relation L (fin_110 I)) : Loc L :=
  ⟨I, fun x y hxy => h x y (funext fun n => hxy n (by exact_mod_cast n.2))⟩

theorem threshold_of_perturbation {W : prime_measure_space_2 p} [W.IsDense] {I₀ : Finset prime_measure_index} {η δ : ℝ} {u u' : W.M.F}
    (hu : measure_threshold_condition I₀ η u) (h : dist u' u ≤ δ) : measure_threshold_condition I₀ (η + δ) u' := by
  have hc := box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) (fin_110 I₀)
  have hC := hc.1.clo_100 hc.2
  unfold measure_threshold_condition at *
  calc dist u' (filtration_level_condition_bounded_filtration_map (fin_110 I₀) u') ≤ dist u' (filtration_level_condition_bounded_filtration_map (fin_110 I₀) u) := dist_proj_le hC _ (proj_mem hC u)
    _ ≤ dist u' u + dist u (filtration_level_condition_bounded_filtration_map (fin_110 I₀) u) := dist_triangle _ _ _
    _ ≤ δ + η := add_le_add h hu
    _ = η + δ := add_comm _ _

theorem measure_threshold_of_le {W : prime_measure_space_2 p} [W.IsDense] {I₀ : Finset prime_measure_index} {Γ Δ : Type} {L : characteristic_locus → Γ}
    {Z : characteristic_locus → Δ} {δ : ℝ} (hL : observable_relation L (fin_110 I₀)) (h : dist (witt_lift_matrix_condition W L) (witt_lift_matrix_condition W Z) ≤ δ) : measure_threshold_condition I₀ δ (witt_lift_matrix_condition W Z) := by
  have h0 : measure_threshold_condition I₀ 0 (witt_lift_matrix_condition W L) := threshold_zero (bou_100.mono (bounded_parameter_set_of_loc (loc_of_observable_projection hL)) hL)
  simpa using threshold_of_perturbation h0 (by rw [dist_comm]; exact h)


section Cone

variable {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)

theorem prime_projection_one_bound {n : ℕ} : nonnegative_function_family_bound n (Cone.pri_103 n (1 : ℝ → ℝ≥0)) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold Cone.pri_103; split_ifs
    · exact measurable_one
    · exact measurable_zero
  · unfold Cone.pri_103; split_ifs <;> simp
  · unfold Cone.pri_103; split_ifs <;> first | omega | simp
  · unfold Cone.pri_103; simp [show ¬ m < n by omega]

open PrimeIntegrals_1 in
theorem witt_lift_eq_add_projection {n : ℕ} {ω : ℕ → ℝ → ℝ≥0} (hω : nonnegative_function_family_bound n ω) :
    extend_witt_coordinate_lift ω n = ω + Cone.pri_103 n (1 : ℝ → ℝ≥0) := by
  funext i μ
  simp only [extend_witt_coordinate_lift, Cone.pri_103, Pi.add_apply]
  split_ifs with h
  · simp
  · simp [hω.2.2.2 i (by omega)]

open PrimeIntegrals_1 in
theorem residue_weight_comparison (hW : pri_102) {n : ℕ} {ρ' : Type} {A : characteristic_locus → ZMod (p ^ (n + 1))} {valuation_filtration_piece : characteristic_locus → ρ'}
    {preserves_base_point_free_forms F₂ : characteristic_locus → ZMod (p ^ n)} {ω : ℕ → ℝ → ℝ≥0} (hω : nonnegative_function_family_bound n ω)
    (h_loc_10644 : ∀ o, (((A o).val : ℕ) : ZMod (p ^ n)) = preserves_base_point_free_forms o) (hU : siegel_uniformization_1 (exi_114 preserves_base_point_free_forms F₂))
    (hI : Indep (fun o => (((((A o)).val / p ^ n : ℕ) : ZMod p), valuation_filtration_piece o)) (exi_114 preserves_base_point_free_forms F₂)) :
    (sum_filtration_increments S n ω preserves_base_point_free_forms ⊞₂ sum_filtration_increments S n ω F₂) ⊞₂ witt_lift_matrix_condition W (exi_114 A valuation_filtration_piece) =
      (sum_filtration_increments S n (extend_witt_coordinate_lift ω n) preserves_base_point_free_forms ⊞₂ sum_filtration_increments S n ω F₂) ⊞₂ witt_lift_matrix_condition W (fun o => (((((A o)).val / p ^ n : ℕ) : ZMod p), valuation_filtration_piece o)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set Z : characteristic_locus → ZMod p × ρ' := fun o => (((((A o)).val / p ^ n : ℕ) : ZMod p), valuation_filtration_piece o) with int_109
  have hL : siegel_uniformization_1 preserves_base_point_free_forms := hU.exists_level_three_translate
  have h_loc_17884 : sum_filtration_increments S n (Cone.pri_103 n 1) preserves_base_point_free_forms = witt_lift_matrix_condition W preserves_base_point_free_forms := by
    rw [Cone.rare_error_matrix_condition S hW le_rfl hL]
    congr 1
    funext o
    simp [Function.comp, dist_le_of_rare_residue_error]
  have h_mem_505 : Indep preserves_base_point_free_forms Z :=
    hI.symm.mono (fun o o' h => congrArg Prod.fst h) (fun _ _ h => h)
  have hA : witt_lift_matrix_condition W (exi_114 A valuation_filtration_piece) = witt_lift_matrix_condition W preserves_base_point_free_forms ⊞₂ witt_lift_matrix_condition W Z := by
    have h1 : witt_lift_matrix_condition W (exi_114 A valuation_filtration_piece) = witt_lift_matrix_condition W (exi_114 preserves_base_point_free_forms Z) := by
      apply valuation_matrix_eq_of_same_fibers
      · intro o o' h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨h3, h4⟩ := Prod.mk.inj h2
        have h_loc_19119 : A o = A o' := eq_of_residue_and_digit ((h_loc_10644 o).trans (h1.trans (h_loc_10644 o').symm)) h3
        show (A o, valuation_filtration_piece o) = (A o', valuation_filtration_piece o')
        rw [h_loc_19119, h4]
      · intro o o' h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        show (preserves_base_point_free_forms o, (((((A o)).val / p ^ n : ℕ) : ZMod p), valuation_filtration_piece o)) = (preserves_base_point_free_forms o', (((((A o')).val / p ^ n : ℕ) : ZMod p), valuation_filtration_piece o'))
        rw [← h_loc_10644 o, ← h_loc_10644 o', h1, h2]
    rw [h1, (independent_sum_and_orthogonality h_mem_505).1]
  have hB : sum_filtration_increments S n (extend_witt_coordinate_lift ω n) preserves_base_point_free_forms = sum_filtration_increments S n ω preserves_base_point_free_forms ⊞₂ witt_lift_matrix_condition W preserves_base_point_free_forms := by
    rw [witt_lift_eq_add_projection hω, Cone.add_head_shift S hω prime_projection_one_bound hL, h_loc_17884]
  obtain ⟨ℒ, h_arg_13434, hmem, hfix, -⟩ := S.exists_additive_pairing_cone_2 (siegel_uniformization_1.uniform_pair_to_vector hU)
  have hu : sum_filtration_increments S n ω preserves_base_point_free_forms ∈ ℒ := hmem 0 _ (Cone.cone_of_nonnegative_family S hω)
  have hw : sum_filtration_increments S n ω F₂ ∈ ℒ := hmem 1 _ (Cone.cone_of_nonnegative_family S hω)
  have hf : witt_lift_matrix_condition W preserves_base_point_free_forms ∈ ℒ := h_loc_17884 ▸ hmem 0 _ (Cone.cone_of_nonnegative_family S prime_projection_one_bound)
  have weierstrass_root_parameters : observable_relation (fun o (α : Fin 2) => ![preserves_base_point_free_forms, F₂] α o) (exi_114 preserves_base_point_free_forms F₂) := by
    intro o o' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    funext α
    fin_cases α
    · simpa using h1
    · simpa using h2
  have h_loc_10436 : ∀ x ∈ ℒ, bou_100 (exi_114 preserves_base_point_free_forms F₂) x := fun x hx => (hfix x hx).2.mono weierstrass_root_parameters
  have key := (indep_dist_and_assoc (W := W) hI (mem_polar_cone_of_local hI.1) (bounded_parameter_set_of_loc hI.1) (h_loc_10436 _ hf)
    (h_loc_10436 _ (h_arg_13434.box _ hu _ hw))).2
  rw [hA, hB]
  calc (sum_filtration_increments S n ω preserves_base_point_free_forms ⊞₂ sum_filtration_increments S n ω F₂) ⊞₂ (witt_lift_matrix_condition W preserves_base_point_free_forms ⊞₂ witt_lift_matrix_condition W Z)
      = (witt_lift_matrix_condition W Z ⊞₂ witt_lift_matrix_condition W preserves_base_point_free_forms) ⊞₂ (sum_filtration_increments S n ω preserves_base_point_free_forms ⊞₂ sum_filtration_increments S n ω F₂) := by
        rw [binary_sum_comm (witt_lift_matrix_condition W preserves_base_point_free_forms) (witt_lift_matrix_condition W Z), binary_sum_comm]
    _ = witt_lift_matrix_condition W Z ⊞₂ (witt_lift_matrix_condition W preserves_base_point_free_forms ⊞₂ (sum_filtration_increments S n ω preserves_base_point_free_forms ⊞₂ sum_filtration_increments S n ω F₂)) := key.symm
    _ = (witt_lift_matrix_condition W preserves_base_point_free_forms ⊞₂ (sum_filtration_increments S n ω preserves_base_point_free_forms ⊞₂ sum_filtration_increments S n ω F₂)) ⊞₂ witt_lift_matrix_condition W Z := binary_sum_comm _ _
    _ = ((sum_filtration_increments S n ω preserves_base_point_free_forms ⊞₂ witt_lift_matrix_condition W preserves_base_point_free_forms) ⊞₂ sum_filtration_increments S n ω F₂) ⊞₂ witt_lift_matrix_condition W Z := by
        rw [← h_arg_13434.indep_pair_reassoc hf hu hw, binary_sum_comm (witt_lift_matrix_condition W preserves_base_point_free_forms) (sum_filtration_increments S n ω preserves_base_point_free_forms)]



theorem interlaced_residue_profile_bound (hW : pri_102) {n : ℕ} {ρ' : Type} {A B : characteristic_locus → ZMod (p ^ (n + 1))} {valuation_filtration_piece : characteristic_locus → ρ'}
    {preserves_base_point_free_forms F₂ : characteristic_locus → ZMod (p ^ n)} {a a₀ c : ℕ → ℝ → ℝ≥0} (ha₀ : nonnegative_function_family_bound n a₀) (hc : nonnegative_function_family_bound n c)
    (h_loc_24305 : ∀ i, ∀ μ ∈ ima_100 p, a i μ = (a₀ + Cone.pri_103 (n + 1) (1 : ℝ → ℝ≥0)) i μ)
    (h_arg_3962 : ∀ o, (((A o).val : ℕ) : ZMod (p ^ n)) = preserves_base_point_free_forms o) (h_arg_3766 : ∀ o, (((B o).val : ℕ) : ZMod (p ^ n)) = F₂ o)
    (hU : siegel_uniformization_1 (exi_114 A B)) (hI : Indep valuation_filtration_piece (exi_114 A B)) :
    (sum_filtration_increments S (n + 1) a A ⊞₂ sum_filtration_increments S (n + 1) c B) ⊞₂ witt_lift_matrix_condition W valuation_filtration_piece =
      (sum_filtration_increments S n a₀ preserves_base_point_free_forms ⊞₂ sum_filtration_increments S n c F₂) ⊞₂ witt_lift_matrix_condition W (exi_114 A valuation_filtration_piece) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hA : siegel_uniformization_1 A := hU.exists_level_three_translate
  have hB : siegel_uniformization_1 B := (hU.comp (uniform_fibers_of_equiv (Equiv.prodComm _ _))).exists_level_three_translate
  have ha₀' : nonnegative_function_family_bound (n + 1) a₀ :=
    ⟨ha₀.1, ha₀.2.1, ha₀.2.2.1, fun m hm => ha₀.2.2.2 m (by omega)⟩
  have hc' : nonnegative_function_family_bound (n + 1) c :=
    ⟨hc.1, hc.2.1, hc.2.2.1, fun m hm => hc.2.2.2 m (by omega)⟩
  have h_loc_17884 : sum_filtration_increments S (n + 1) (Cone.pri_103 (n + 1) 1) A = witt_lift_matrix_condition W A := by
    rw [Cone.rare_error_matrix_condition S hW le_rfl hA]
    congr 1
    funext o
    simp [Function.comp, dist_le_of_rare_residue_error]
  have hPa : sum_filtration_increments S (n + 1) a A = sum_filtration_increments S (n + 1) a₀ A ⊞₂ witt_lift_matrix_condition W A := by
    rw [Cone.sum_filtration_increments_congr_1 S h_loc_24305, Cone.add_head_shift S ha₀' prime_projection_one_bound hA, h_loc_17884]
  have parabolic_automorphism_of_scale : sum_filtration_increments S (n + 1) a₀ A = sum_filtration_increments S n a₀ preserves_base_point_free_forms := by
    rw [(Cone.filtration_sum_descends S ha₀ (Nat.le_succ n) hA).2]
    congr 1
    funext o
    simp [Function.comp, dist_le_of_rare_residue_error, h_arg_3962]
  have parabolic_automorphism_and_mul_inv : sum_filtration_increments S (n + 1) c B = sum_filtration_increments S n c F₂ := by
    rw [(Cone.filtration_sum_descends S hc (Nat.le_succ n) hB).2]
    congr 1
    funext o
    simp [Function.comp, dist_le_of_rare_residue_error, h_arg_3766]
  have h_le_1577 : Indep A valuation_filtration_piece := hI.symm.mono (fun _ _ h => congrArg Prod.fst h) (fun _ _ h => h)
  have hF : witt_lift_matrix_condition W (exi_114 A valuation_filtration_piece) = witt_lift_matrix_condition W A ⊞₂ witt_lift_matrix_condition W valuation_filtration_piece := (independent_sum_and_orthogonality h_le_1577).1
  obtain ⟨ℒ, h_arg_13434, hmem, hfix, -⟩ := S.exists_additive_pairing_cone_2 (siegel_uniformization_1.uniform_pair_to_vector hU)
  have hu : sum_filtration_increments S (n + 1) a₀ A ∈ ℒ := hmem 0 _ (Cone.cone_of_nonnegative_family S ha₀')
  have hw : sum_filtration_increments S (n + 1) c B ∈ ℒ := hmem 1 _ (Cone.cone_of_nonnegative_family S hc')
  have hf : witt_lift_matrix_condition W A ∈ ℒ := h_loc_17884 ▸ hmem 0 _ (Cone.cone_of_nonnegative_family S prime_projection_one_bound)
  have weierstrass_root_parameters : observable_relation (fun o (α : Fin 2) => ![A, B] α o) (exi_114 A B) := by
    intro o o' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    funext α
    fin_cases α
    · simpa using h1
    · simpa using h2
  have h_loc_10436 : ∀ x ∈ ℒ, bou_100 (exi_114 A B) x := fun x hx => (hfix x hx).2.mono weierstrass_root_parameters
  have key := (indep_dist_and_assoc (W := W) hI (mem_polar_cone_of_local hI.1) (bounded_parameter_set_of_loc hI.1) (h_loc_10436 _ hf)
    (h_loc_10436 _ (h_arg_13434.box _ hu _ hw))).2
  rw [hPa, ← parabolic_automorphism_of_scale, ← parabolic_automorphism_and_mul_inv, hF]
  set u := sum_filtration_increments S (n + 1) a₀ A
  set w := sum_filtration_increments S (n + 1) c B
  calc ((u ⊞₂ witt_lift_matrix_condition W A) ⊞₂ w) ⊞₂ witt_lift_matrix_condition W valuation_filtration_piece = (witt_lift_matrix_condition W A ⊞₂ (u ⊞₂ w)) ⊞₂ witt_lift_matrix_condition W valuation_filtration_piece := by
        rw [binary_sum_comm u (witt_lift_matrix_condition W A), h_arg_13434.indep_pair_reassoc hf hu hw]
    _ = witt_lift_matrix_condition W valuation_filtration_piece ⊞₂ (witt_lift_matrix_condition W A ⊞₂ (u ⊞₂ w)) := binary_sum_comm _ _
    _ = (witt_lift_matrix_condition W valuation_filtration_piece ⊞₂ witt_lift_matrix_condition W A) ⊞₂ (u ⊞₂ w) := key
    _ = (u ⊞₂ w) ⊞₂ (witt_lift_matrix_condition W A ⊞₂ witt_lift_matrix_condition W valuation_filtration_piece) := by rw [binary_sum_comm (witt_lift_matrix_condition W valuation_filtration_piece) (witt_lift_matrix_condition W A), binary_sum_comm]


end Cone

end com_125.PrimeMeasure_2
