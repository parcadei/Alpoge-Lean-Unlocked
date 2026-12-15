module

public import P.ConeSumLeAdd_M91343
public import P.MixedRadixLt_M24918

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis ModularSum

variable {w : FlatUltrafilterModel} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → ValuativeRankOneBounds g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.InvariantPairApproximation sc (q α) (S α).concatenate_intervals} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

private theorem mixed_radix_residue_injective {h D : ℕ} [NeZero h] [NeZero D] [NeZero (D * h ^ 2)] {v v' : ZMod (h ^ 2)}
    {y y' : ZMod D}
    (he : ((v.val * D + y.val : ℕ) : ZMod (D * h ^ 2)) = ((v'.val * D + y'.val : ℕ) : ZMod (D * h ^ 2))) :
    v = v' ∧ y = y' := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne _)
  have := ModularMeasure_12.nat_eq_of_zmod_cast_eq (ModularMeasure_12.mixed_radix_lt (ZMod.val_lt v) y.val_lt)
    (ModularMeasure_12.mixed_radix_lt (ZMod.val_lt v') y'.val_lt) he
  obtain ⟨h1, h2⟩ := ModularMeasure_12.eq_of_coordinate_data hD y.val_lt y'.val_lt this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

private theorem residue_difference_eq {h D : ℕ} [NeZero h] [NeZero D] {a a' : ZMod h} {l l' : ZMod D} (y : ZMod D)
    (he : ((a.val * D + l.val : ℕ) : ZMod (h * D)) - ((y.val : ℕ) : ZMod (h * D)) =
      ((a'.val * D + l'.val : ℕ) : ZMod (h * D)) - ((y.val : ℕ) : ZMod (h * D))) : a = a' ∧ l = l' := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne _)
  have lie_bracket_eq_zero_of_ne := sub_left_inj.1 he
  have hlt : ∀ {b x : ℕ}, b < h → x < D → b * D + x < h * D := fun hb hx => by
    rw [mul_comm h]; exact ModularMeasure_12.mixed_radix_lt hb hx
  have := ModularMeasure_12.nat_eq_of_zmod_cast_eq (hlt a.val_lt l.val_lt) (hlt a'.val_lt l'.val_lt) lie_bracket_eq_zero_of_ne
  obtain ⟨h1, h2⟩ := ModularMeasure_12.eq_of_coordinate_data hD l.val_lt l'.val_lt this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

private theorem galois_residue_approximation (ST : GaloisApproximationFamily w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : characteristic_locus → ∀ α, ZMod (q α)) (Rx : characteristic_locus → ∀ α, Fin (v α)) (U : characteristic_locus → ∀ α, ZMod (ST.exponents α))
    (V₀ : characteristic_locus → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : characteristic_locus → ∀ _ : σ, ZMod ST.h) (L : characteristic_locus → ∀ α, ZMod (ST.D α))
    (Y₀ : characteristic_locus → ∀ α, ZMod (ST.D α)) (wed_100 : siegel_uniformization_1 (exi_114 (exi_114 X Rx) (exi_114 (exi_114 U (exi_114 V₀ (exi_114 H L))) Y₀))) :
    siegel_uniformization_1 (fun ω α => (X ω α, combine_coordinate_families_1 (fun _ => ST.h) ST.D V₀ Y₀ ω α)) := by
  let f : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) × (((∀ α, ZMod (ST.exponents α)) × ((∀ _ : σ, ZMod (ST.h ^ 2)) ×
      ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α))))) × (∀ α, ZMod (ST.D α))) →
      (∀ α, ZMod (q α) × ZMod (ST.D α * ST.h ^ 2)) × ((∀ α, Fin (v α)) × ((∀ α, ZMod (ST.exponents α)) ×
        ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α))))) := fun p =>
    (fun α => (p.1.1 α, (((p.2.1.2.1 α).val * ST.D α + (p.2.2 α).val : ℕ) : ZMod (ST.D α * ST.h ^ 2))),
      (p.1.2, (p.2.1.1, p.2.1.2.2)))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, elliptic_quotient_parameter, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', h_arg_7175, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hu, h_loc_110, hl⟩ := he
      have k : ∀ α, x α = x' α ∧ elliptic_quotient_parameter α = h_arg_7175 α ∧ y α = y' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := mixed_radix_residue_injective e.2
        exact ⟨e.1, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have h_loc_23247 : elliptic_quotient_parameter = h_arg_7175 := funext fun α => (k α).2.1
      have hy : y = y' := funext fun α => (k α).2.2
      subst hr hu h_loc_110 hl hx h_loc_23247 hy
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_mul_distrib,
        Finset.prod_pow]
      ring
  exact FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.siegel_uniformization_comp_equiv wed_100 (Equiv.ofBijective f hf))

private theorem galois_approximation_residue_bound (ST : GaloisApproximationFamily w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : characteristic_locus → ∀ α, ZMod (q α)) (Rx : characteristic_locus → ∀ α, Fin (v α)) (U : characteristic_locus → ∀ α, ZMod (ST.exponents α))
    (V₀ : characteristic_locus → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : characteristic_locus → ∀ _ : σ, ZMod ST.h) (L : characteristic_locus → ∀ α, ZMod (ST.D α))
    (Y₀ : characteristic_locus → ∀ α, ZMod (ST.D α)) (wed_100 : siegel_uniformization_1 (exi_114 (exi_114 X Rx) (exi_114 (exi_114 U (exi_114 V₀ (exi_114 H L))) Y₀))) :
    siegel_uniformization_1 (fun ω α => (combine_residue_coordinates_of_basis q ST.exponents (fun _ => ST.h) ST.D P X U (combine_coordinate_families_1 (fun _ => ST.h) ST.D V₀ Y₀) ω α,
      U ω α - ((P * (combine_coordinate_families_1 (fun _ => ST.h) ST.D V₀ Y₀ ω α).val : ℕ) : ZMod (ST.exponents α)),
      combine_coordinate_families_1 (fun _ => ST.h) ST.D V₀ Y₀ ω α)) := by
  let integer_constraint_entry : ∀ α, ZMod (ST.h ^ 2) → ZMod (ST.D α) → ZMod (ST.D α * ST.h ^ 2) := fun α a b =>
    ((a.val * ST.D α + b.val : ℕ) : ZMod (ST.D α * ST.h ^ 2))
  let f : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) × (((∀ α, ZMod (ST.exponents α)) × ((∀ _ : σ, ZMod (ST.h ^ 2)) ×
      ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α))))) × (∀ α, ZMod (ST.D α))) →
      (∀ α, ZMod (q α) × ZMod (ST.exponents α) × ZMod (ST.D α * ST.h ^ 2)) × ((∀ α, Fin (v α)) ×
        ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α)))) := fun p =>
    (fun α => (p.1.1 α + ((P * (integer_constraint_entry α (p.2.1.2.1 α) (p.2.2 α)).val : ℕ) : ZMod (q α)) -
        (((p.2.1.1 α).val : ℕ) : ZMod (q α)),
      p.2.1.1 α - ((P * (integer_constraint_entry α (p.2.1.2.1 α) (p.2.2 α)).val : ℕ) : ZMod (ST.exponents α)),
      integer_constraint_entry α (p.2.1.2.1 α) (p.2.2 α)), (p.1.2, p.2.1.2.2))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, elliptic_quotient_parameter, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', h_arg_7175, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, h_loc_110, hl⟩ := he
      have k : ∀ α, x α = x' α ∧ u α = u' α ∧ elliptic_quotient_parameter α = h_arg_7175 α ∧ y α = y' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨eZ, log_104, split_variable_equiv⟩ := e
        obtain ⟨e1, e2⟩ := mixed_radix_residue_injective split_variable_equiv
        rw [e1, e2] at eZ log_104
        have map_partial_sum := sub_left_inj.1 log_104
        rw [map_partial_sum] at eZ
        exact ⟨add_left_inj _ |>.1 (sub_left_inj.1 eZ), map_partial_sum, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have hu : u = u' := funext fun α => (k α).2.1
      have h_loc_23247 : elliptic_quotient_parameter = h_arg_7175 := funext fun α => (k α).2.2.1
      have hy : y = y' := funext fun α => (k α).2.2.2
      subst hr h_loc_110 hl hx hu h_loc_23247 hy
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_mul_distrib,
        Finset.prod_pow]
      ring
  exact FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.siegel_uniformization_comp_equiv wed_100 (Equiv.ofBijective f hf))

private theorem coordinate_extension_joint_relation (ST : GaloisApproximationFamily w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : characteristic_locus → ∀ α, ZMod (q α)) (Rx : characteristic_locus → ∀ α, Fin (v α)) (U : characteristic_locus → ∀ α, ZMod (ST.exponents α))
    (V₀ : characteristic_locus → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : characteristic_locus → ∀ _ : σ, ZMod ST.h) (L : characteristic_locus → ∀ α, ZMod (ST.D α))
    (Y₀ : characteristic_locus → ∀ α, ZMod (ST.D α)) (wed_100 : siegel_uniformization_1 (exi_114 (exi_114 X Rx) (exi_114 (exi_114 U (exi_114 V₀ (exi_114 H L))) Y₀))) :
    siegel_uniformization_1 (fun ω α => (X ω α, combine_coordinates_at_product_modulus (fun _ => ST.h) ST.D H L Y₀ ω α)) := by
  let f : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) × (((∀ α, ZMod (ST.exponents α)) × ((∀ _ : σ, ZMod (ST.h ^ 2)) ×
      ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α))))) × (∀ α, ZMod (ST.D α))) →
      (∀ α, ZMod (q α) × ZMod (ST.h * ST.D α)) × ((∀ α, Fin (v α)) × ((∀ α, ZMod (ST.exponents α)) ×
        ((∀ _ : σ, ZMod (ST.h ^ 2)) × (∀ α, ZMod (ST.D α))))) := fun p =>
    (fun α => (p.1.1 α, (((p.2.1.2.2.1 α).val * ST.D α + (p.2.1.2.2.2 α).val : ℕ) : ZMod (ST.h * ST.D α)) -
        (((p.2.2 α).val : ℕ) : ZMod (ST.h * ST.D α))),
      (p.1.2, (p.2.1.1, (p.2.1.2.1, p.2.2))))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, elliptic_quotient_parameter, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', h_arg_7175, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hu, h_loc_23247, hy⟩ := he
      subst hr hu h_loc_23247 hy
      have k : ∀ α, x α = x' α ∧ hh α = hh' α ∧ l α = l' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := residue_difference_eq (y α) e.2
        exact ⟨e.1, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have h_loc_12741 : hh = hh' := funext fun α => (k α).2.1
      have hl : l = l' := funext fun α => (k α).2.2
      subst hx h_loc_12741 hl
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_mul_distrib,
        Finset.prod_pow]
      ring
  exact FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.siegel_uniformization_comp_equiv wed_100 (Equiv.ofBijective f hf))

theorem galois_approximation_lift_bound (ST : GaloisApproximationFamily w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : characteristic_locus → ∀ α, ZMod (q α)) (Rx : characteristic_locus → ∀ α, Fin (v α)) (U : characteristic_locus → ∀ α, ZMod (ST.exponents α))
    (V₀ : characteristic_locus → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : characteristic_locus → ∀ _ : σ, ZMod ST.h) (L : characteristic_locus → ∀ α, ZMod (ST.D α))
    (Y₀ : characteristic_locus → ∀ α, ZMod (ST.D α)) (wed_100 : siegel_uniformization_1 (exi_114 (exi_114 X Rx) (exi_114 (exi_114 U (exi_114 V₀ (exi_114 H L))) Y₀))) :
    let upper_half_plane_quadruple := combine_coordinate_families_1 (fun _ => ST.h) ST.D V₀ Y₀
    let Z := combine_residue_coordinates_of_basis q ST.exponents (fun _ => ST.h) ST.D P X U upper_half_plane_quadruple
    let U₀ : characteristic_locus → ∀ α, ZMod (ST.exponents α) := fun ω α => U ω α - ((P * (upper_half_plane_quadruple ω α).val : ℕ) : ZMod (ST.exponents α))
    siegel_uniformization_1 (fun ω α => (Z ω α, U₀ ω α, upper_half_plane_quadruple ω α)) ∧ siegel_uniformization_1 U₀ ∧
      (∀ α, observable_relation (fun ω => X ω α) (fun ω => (Z ω α, U₀ ω α, upper_half_plane_quadruple ω α))) ∧
      (∀ α, siegel_uniformization_1 (exi_114 (fun ω => X ω α) (fun ω => upper_half_plane_quadruple ω α))) ∧
      ∀ α, thi_100 (fun ω => exists_uniform_adjoint_residual_bound (fun ω => X ω α) ω ≠ exists_uniform_adjoint_residual_bound (fun ω => Z ω α) ω + exists_uniform_adjoint_residual_bound (fun ω => U₀ ω α) ω) ≤
        4 * (sc.T ^ 40)⁻¹ := by
  intro upper_half_plane_quadruple Z U₀
  have hT : siegel_uniformization_1 (fun ω α => (Z ω α, U₀ ω α, upper_half_plane_quadruple ω α)) := galois_approximation_residue_bound ST X Rx U V₀ H L Y₀ wed_100
  have hXY : siegel_uniformization_1 (fun ω α => (X ω α, upper_half_plane_quadruple ω α)) := galois_residue_approximation ST X Rx U V₀ H L Y₀ wed_100
  have h_mem_114 : siegel_uniformization_1 U := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.uniformization_right wed_100))
  have k : ∀ ω α, X ω α = Z ω α + (((U ω α).val : ℕ) : ZMod (q α)) - ((P * (upper_half_plane_quadruple ω α).val : ℕ) : ZMod (q α)) := by
    intro ω α
    simp only [Z, combine_residue_coordinates_of_basis]
    ring
  refine ⟨hT, ?_, ?_, fun α => (joint_iff_marginals_and_independence.1 hXY).1 α, ?_⟩
  · let e : (∀ α, ZMod (q α) × ZMod (ST.exponents α) × ZMod (ST.D α * ST.h ^ 2)) ≃
        (∀ α, ZMod (ST.exponents α)) × (∀ α, ZMod (q α) × ZMod (ST.D α * ST.h ^ 2)) :=
      { toFun := fun t => (fun α => (t α).2.1, fun α => ((t α).1, (t α).2.2))
        invFun := fun p α => ((p.2 α).1, p.1 α, (p.2 α).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.siegel_uniformization_comp_equiv hT e)
  · intro α ω ω' he
    simp only [Prod.mk.injEq] at he
    obtain ⟨eZ, log_104, split_variable_equiv⟩ := he
    have hU : U ω α = U ω' α := by
      have h1 : U ω α = U₀ ω α + ((P * (upper_half_plane_quadruple ω α).val : ℕ) : ZMod (ST.exponents α)) := (sub_add_cancel _ _).symm
      have h2 : U ω' α = U₀ ω' α + ((P * (upper_half_plane_quadruple ω' α).val : ℕ) : ZMod (ST.exponents α)) := (sub_add_cancel _ _).symm
      rw [h1, h2, log_104, split_variable_equiv]
    show X ω α = X ω' α
    rw [k ω α, k ω' α, eZ, hU, split_variable_equiv]
  · intro α
    have h_loc_10422 : siegel_uniformization_1 (fun ω => Z ω α) := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 ((joint_iff_marginals_and_independence.1 hT).1 α)
    have h_loc_1831 : siegel_uniformization_1 (fun ω => U ω α) := (joint_iff_marginals_and_independence.1 h_mem_114).1 α
    have hPN : (0 : ℝ) < (P : ℝ) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) :=
      mul_pos (by exact_mod_cast P.2.pos) (by exact_mod_cast NeZero.pos _)
    have tan_101 : (0 : ℝ) ≤ ST.exponents α := Nat.cast_nonneg _
    have h1 : (P : ℝ) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ (sc.T ^ 40)⁻¹ * ST.exponents α :=
      calc (P : ℝ) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ 4 * (P : ℝ) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by linarith
        _ ≤ ST.sc'.τ * ST.exponents α := ST.scaled_degree_le_tau_mul α
        _ ≤ (sc.T ^ 40)⁻¹ * ST.exponents α := mul_le_mul_of_nonneg_right ST.τ''.2.2.2 tan_101
    have hpos : 0 < sc.T ^ 40 := by
      rcases (show (0 : ℝ) ≤ sc.T ^ 40 by positivity).lt_or_eq with hlt | heq
      · exact hlt
      · rw [← heq, inv_zero, zero_mul] at h1
        linarith
    have h2 : (ST.exponents α : ℝ) ≤ (sc.T ^ 40)⁻¹ * q α := by
      rw [inv_mul_eq_div, le_div_iff₀ hpos]
      exact ST.mul_scale_pow_le α
    have hb := ModularMeasure_12.siegel_uniformization_add_scaled (P := (P : ℕ)) (Y := fun ω => upper_half_plane_quadruple ω α) h_loc_10422 h_loc_1831 (fun ω => k ω α) h1 h2
    have hi : (0 : ℝ) ≤ (sc.T ^ 40)⁻¹ := inv_nonneg.2 hpos.le
    exact hb.trans (by linarith)

theorem galois_approximation_coordinate_bound (ST : GaloisApproximationFamily w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : characteristic_locus → ∀ α, ZMod (q α)) (Rx : characteristic_locus → ∀ α, Fin (v α)) (U : characteristic_locus → ∀ α, ZMod (ST.exponents α))
    (V₀ : characteristic_locus → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : characteristic_locus → ∀ _ : σ, ZMod ST.h) (L : characteristic_locus → ∀ α, ZMod (ST.D α))
    (Y₀ : characteristic_locus → ∀ α, ZMod (ST.D α)) (wed_100 : siegel_uniformization_1 (exi_114 (exi_114 X Rx) (exi_114 (exi_114 U (exi_114 V₀ (exi_114 H L))) Y₀))) :
    siegel_uniformization_1 (lift_galois_coordinates ST V₀ H L) ∧ ∀ α, thi_100 (fun ω => combine_residue_coordinates_mod_n_mul_h_sq (fun _ => ST.h) ST.D (combine_coordinate_families_1 (fun _ => ST.h) ST.D V₀ Y₀)
      (combine_coordinates_at_product_modulus (fun _ => ST.h) ST.D H L Y₀) ω α ≠ lift_galois_coordinates ST V₀ H L ω α) ≤ 2 / ST.h := by
  have hG : siegel_uniformization_1 (exi_114 U (exi_114 V₀ (exi_114 H L))) := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.uniformization_right wed_100)
  refine ⟨ModularMeasure_12.square_modulus_coordinate_decomposition hG, fun α => ?_⟩
  have h_loc_3049 : siegel_uniformization_1 H := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.uniformization_right (FiniteMeasureModels.uniformization_right hG))
  have hH : siegel_uniformization_1 (fun ω => H ω α) := (joint_iff_marginals_and_independence.1 h_loc_3049).1 α
  have hb := ModularMeasure_12.frame_matrix_modular_expansion (D := ST.D α) (V₀ := fun ω => V₀ ω α) (L := fun ω => L ω α)
    (Y₀ := fun ω => Y₀ ω α) hH
  have hh : (0 : ℝ) < ST.h := by exact_mod_cast NeZero.pos ST.h
  exact hb.trans (div_le_div_of_nonneg_right (by norm_num) hh.le)

theorem galois_approximation_family_bound (ST : GaloisApproximationFamily w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : characteristic_locus → ∀ α, ZMod (q α)) (Rx : characteristic_locus → ∀ α, Fin (v α)) (U : characteristic_locus → ∀ α, ZMod (ST.exponents α))
    (V₀ : characteristic_locus → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : characteristic_locus → ∀ _ : σ, ZMod ST.h) (L : characteristic_locus → ∀ α, ZMod (ST.D α))
    (Y₀ : characteristic_locus → ∀ α, ZMod (ST.D α)) (wed_100 : siegel_uniformization_1 (exi_114 (exi_114 X Rx) (exi_114 (exi_114 U (exi_114 V₀ (exi_114 H L))) Y₀)))
    (h_loc_191 : residue_coordinate_space)
    (h_loc_12784 : prime_power_lift_condition_reindex h_loc_191 (combine_residue_coordinates_of_basis q ST.exponents (fun _ => ST.h) ST.D P X U (combine_coordinate_families_1 (fun _ => ST.h) ST.D V₀ Y₀)) =
      combine_residue_coordinates_of_basis q ST.exponents (fun _ => ST.h) ST.D P X U (combine_coordinate_families_1 (fun _ => ST.h) ST.D V₀ Y₀))
    (h_loc_9466 : prime_power_lift_condition_reindex h_loc_191 U = U) (h_loc_12284 : prime_power_lift_condition_reindex h_loc_191 (combine_coordinates_at_product_modulus (fun _ => ST.h) ST.D H L Y₀) = combine_coordinates_at_product_modulus (fun _ => ST.h) ST.D H L Y₀)
    (h_loc_23827 : prime_power_lift_condition_reindex h_loc_191 (combine_coordinate_families_1 (fun _ => ST.h) ST.D V₀ Y₀) =
      combine_residue_coordinates_mod_n_mul_h_sq (fun _ => ST.h) ST.D (combine_coordinate_families_1 (fun _ => ST.h) ST.D V₀ Y₀) (combine_coordinates_at_product_modulus (fun _ => ST.h) ST.D H L Y₀)) :
    siegel_uniformization_1 (fun ω α => (X ω α, combine_coordinates_at_product_modulus (fun _ => ST.h) ST.D H L Y₀ ω α)) ∧
      ∀ α, thi_100 (fun ω => prime_power_lift_condition_reindex h_loc_191 X ω α ≠ valuation_of_directional_difference (fun ω => X ω α)
        (fun ω => -((P : ℤ) * ((combine_coordinates_at_product_modulus (fun _ => ST.h) ST.D H L Y₀ ω α).val : ℤ))) ω) ≤ 1 / ST.h := by
  refine ⟨coordinate_extension_joint_relation ST X Rx U V₀ H L Y₀ wed_100, fun α => ?_⟩
  have h_loc_18776 : siegel_uniformization_1 (fun ω => combine_coordinate_families_1 (fun _ => ST.h) ST.D V₀ Y₀ ω α) :=
    FiniteMeasureModels.uniformization_right ((joint_iff_marginals_and_independence.1 (galois_residue_approximation ST X Rx U V₀ H L Y₀ wed_100)).1 α)
  set upper_half_plane_quadruple := combine_coordinate_families_1 (fun _ => ST.h) ST.D V₀ Y₀ with h_loc_2056
  set W := combine_coordinates_at_product_modulus (fun _ => ST.h) ST.D H L Y₀ with hW
  set Z := combine_residue_coordinates_of_basis q ST.exponents (fun _ => ST.h) ST.D P X U upper_half_plane_quadruple with int_109
  have k : ∀ ω, X ω α = Z ω α + (((U ω α).val : ℕ) : ZMod (q α)) - ((P * (upper_half_plane_quadruple ω α).val : ℕ) : ZMod (q α)) := by
    intro ω
    rw [int_109]
    simp only [combine_residue_coordinates_of_basis]
    ring
  have hX' : ∀ ω, prime_power_lift_condition_reindex h_loc_191 X ω α = X ω α + (((P : ℕ) * (upper_half_plane_quadruple ω α).val : ℕ) : ZMod (q α)) -
      (((P : ℕ) * (upper_half_plane_quadruple ω α + (((W ω α).val : ℕ) : ZMod (ST.D α * ST.h ^ 2))).val : ℕ) : ZMod (q α)) := by
    intro ω
    have eZ : Z (h_loc_191.1.symm ω) α = Z ω α := congrFun (congrFun h_loc_12784 ω) α
    have log_104 : U (h_loc_191.1.symm ω) α = U ω α := congrFun (congrFun h_loc_9466 ω) α
    have split_variable_equiv : upper_half_plane_quadruple (h_loc_191.1.symm ω) α = upper_half_plane_quadruple ω α + (((W ω α).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)) :=
      congrFun (congrFun h_loc_23827 ω) α
    show X (h_loc_191.1.symm ω) α = _
    rw [k (h_loc_191.1.symm ω), eZ, log_104, split_variable_equiv, k ω]
    ring
  have hh : (0 : ℝ) < ST.h := by exact_mod_cast NeZero.pos ST.h
  have hM : ((ST.h * ST.D α : ℕ) : ℝ) ≤ 1 / ST.h * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by
    rw [show ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) = ST.h * ((ST.h * ST.D α : ℕ) : ℝ) by push_cast; ring,
      ← mul_assoc, one_div_mul_cancel hh.ne', one_mul]
  have hb := ModularMeasure_12.endpoint_box_bound (X := fun ω => X ω α) (X' := fun ω => prime_power_lift_condition_reindex h_loc_191 X ω α)
    (W := fun ω => W ω α) h_loc_18776 hX' hM
  convert hb using 6
  push_cast
  ring

end com_125
