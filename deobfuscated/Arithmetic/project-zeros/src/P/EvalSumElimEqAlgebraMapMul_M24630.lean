module
public import P.PointwiseSumMem_M44625
import P.SumCharacterMap_M52599

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ModularBlockMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeMeasure_12

variable {w : com_125.FlatUltrafilterModel}

section Blocks

variable {Pl h_arg_11590 σ : Type}

def eval_sum_elim_eq_algebra_map_mul (e : endpoint_order_condition Pl h_arg_11590 σ) (α : σ) : Pl ⊕ h_arg_11590 :=
  match e.symm α with
  | .inl (π, _) => .inl π
  | .inr i => .inr i

theorem block_index_inl (e : endpoint_order_condition Pl h_arg_11590 σ) (π : Pl) (i : Fin 2) : eval_sum_elim_eq_algebra_map_mul e (e (.inl (π, i))) = .inl π := by
  simp [eval_sum_elim_eq_algebra_map_mul]

theorem block_equiv_apply_right (e : endpoint_order_condition Pl h_arg_11590 σ) (j : h_arg_11590) : eval_sum_elim_eq_algebra_map_mul e (e (.inr j)) = .inr j := by
  simp [eval_sum_elim_eq_algebra_map_mul]

theorem endpoint_index_inl_iff (e : endpoint_order_condition Pl h_arg_11590 σ) (α : σ) (π : Pl) :
    eval_sum_elim_eq_algebra_map_mul e α = .inl π ↔ α = e.up π ∨ α = e.lo π := by
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π', i⟩ | j
  · rw [block_index_inl]
    simp only [Sum.inl.injEq, endpoint_order_condition.up, endpoint_order_condition.lo, e.injective.eq_iff, Prod.mk.injEq]
    fin_cases i <;> simp
  · rw [block_equiv_apply_right]
    simp [endpoint_order_condition.up, endpoint_order_condition.lo, e.injective.eq_iff]

theorem endpoint_index_inr_iff (e : endpoint_order_condition Pl h_arg_11590 σ) (α : σ) (j : h_arg_11590) : eval_sum_elim_eq_algebra_map_mul e α = .inr j ↔ α = e (.inr j) := by
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π', i⟩ | j'
  · rw [block_index_inl]
    simp [e.injective.eq_iff]
  · rw [block_equiv_apply_right]
    simp [e.injective.eq_iff]

theorem upper_ne_lower (e : endpoint_order_condition Pl h_arg_11590 σ) (π : Pl) : e.up π ≠ e.lo π := by
  intro h
  have := e.injective h
  simp at this

theorem not_torus_lower (e : endpoint_order_condition Pl h_arg_11590 σ) (π : Pl) : ¬ e.torus_realization_condition (e.lo π) := by
  rintro ⟨π', h⟩
  have := e.injective h
  simp at this

theorem not_torus_inr (e : endpoint_order_condition Pl h_arg_11590 σ) (j : h_arg_11590) : ¬ e.torus_realization_condition (e (.inr j)) := by
  rintro ⟨π', h⟩
  have := e.injective h
  simp at this

theorem polynomial_estimate_congr (e : endpoint_order_condition Pl h_arg_11590 σ) {Q : σ → ℕ} (u : ℤ) (X X' : Box Q) (α : σ)
    (h : ∀ β, eval_sum_elim_eq_algebra_map_mul e β = eval_sum_elim_eq_algebra_map_mul e α → X β = X' β) : e.finite_polynomial_system_estimate u X α = e.finite_polynomial_system_estimate u X' α := by
  by_cases height_linear_forms_le : e.torus_realization_condition α
  · obtain ⟨π, rfl⟩ := height_linear_forms_le
    have hlo : eval_sum_elim_eq_algebra_map_mul e (e.lo π) = eval_sum_elim_eq_algebra_map_mul e (e.up π) := by
      rw [endpoint_order_condition.up, endpoint_order_condition.lo, block_index_inl, block_index_inl]
    rw [e.system_estimate_up, e.system_estimate_up, h (e.up π) rfl, h (e.lo π) hlo]
  · rw [e.box_update_apply_of_inactive u X α height_linear_forms_le, e.box_update_apply_of_inactive u X' α height_linear_forms_le]
    exact h α rfl

end Blocks

section dyadic_multivariate_degree_condition

variable {Pl h_arg_11590 σ : Type}

def residue_block_type (e : endpoint_order_condition Pl h_arg_11590 σ) (Q : σ → ℕ) : Pl ⊕ h_arg_11590 → Type
  | .inl π => Box fun i : Fin 2 => Q (pair_coordinate e π i)
  | .inr j => ZMod (Q (e (.inr j)))

instance fintype_pair_residue (e : endpoint_order_condition Pl h_arg_11590 σ) (Q : σ → ℕ) [∀ α, NeZero (Q α)] :
    ∀ x, Fintype (residue_block_type e Q x)
  | .inl π => (inferInstance : Fintype (Box fun i : Fin 2 => Q (pair_coordinate e π i)))
  | .inr j => (inferInstance : Fintype (ZMod (Q (e (.inr j)))))

def filtration_estimate_of_indep (e : endpoint_order_condition Pl h_arg_11590 σ) (Q : σ → ℕ) (X : Box Q) : ∀ x, residue_block_type e Q x
  | .inl π => fun i => X (pair_coordinate e π i)
  | .inr j => X (e (.inr j))

def unblock (e : endpoint_order_condition Pl h_arg_11590 σ) (Q : σ → ℕ) (Y : ∀ x, residue_block_type e Q x) :
    ∀ y : (Pl × Fin 2) ⊕ h_arg_11590, ZMod (Q (e y))
  | .inl (π, i) => Y (.inl π) i
  | .inr j => Y (.inr j)

def box_fiber_equiv_1 (e : endpoint_order_condition Pl h_arg_11590 σ) (Q : σ → ℕ) : Box Q ≃ ∀ x, residue_block_type e Q x where
  toFun := filtration_estimate_of_indep e Q
  invFun Y := Equiv.piCongrLeft (fun α => ZMod (Q α)) e (unblock e Q Y)
  left_inv X := by
    funext α
    obtain ⟨y, rfl⟩ := e.surjective α
    show (Equiv.piCongrLeft (fun α => ZMod (Q α)) e (unblock e Q (filtration_estimate_of_indep e Q X))) (e y) = X (e y)
    rw [Equiv.piCongrLeft_apply_apply]
    rcases y with ⟨π, i⟩ | j <;> rfl
  right_inv Y := by
    funext x
    rcases x with π | j
    · funext i
      show (Equiv.piCongrLeft (fun α => ZMod (Q α)) e (unblock e Q Y)) (e (.inl (π, i))) = _
      rw [Equiv.piCongrLeft_apply_apply]
      rfl
    · show (Equiv.piCongrLeft (fun α => ZMod (Q α)) e (unblock e Q Y)) (e (.inr j)) = _
      rw [Equiv.piCongrLeft_apply_apply]
      rfl

theorem uniform_box_image (e : endpoint_order_condition Pl h_arg_11590 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] [Fintype σ] [DecidableEq σ]
    [Fintype Pl] [Fintype h_arg_11590] [DecidableEq Pl] [DecidableEq h_arg_11590] {X : characteristic_locus → Box Q} (hX : siegel_uniformization_1 X) : siegel_uniformization_1 fun o => filtration_estimate_of_indep e Q (X o) :=
  FiniteIndexData.uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv (box_fiber_equiv_1 e Q)) X hX

def reindex_pair_coordinates (e : endpoint_order_condition Pl h_arg_11590 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, Inv_100 w (ZMod (Q α))) (u : ℤ) :
    ∀ x, Inv_100 w (residue_block_type e Q x)
  | .inl π => siegel_family_product variable_change_equiv (fun i => J (pair_coordinate e π i)) u
  | .inr j => J (e (.inr j))

end dyadic_multivariate_degree_condition

section h_arg_5866

variable {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [DecidableEq Pl] [DecidableEq h_arg_11590] [Fintype σ]
  [DecidableEq σ]

theorem product_family_endpoint_eval (e : endpoint_order_condition Pl h_arg_11590 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, Inv_100 w (ZMod (Q α))) (u : ℤ)
    (X : characteristic_locus → Box Q) (hX : siegel_uniformization_1 X) :
    (siegel_family_product e J u).Y X = (Inv_100.wei_100 (reindex_pair_coordinates e J u)).Y (fun o => filtration_estimate_of_indep e Q (X o)) := by
  set p : σ → w.A.M.F := fun α => (J α).Y (fun o => e.finite_polynomial_system_estimate u (X o) α) with hp
  have hU : ∀ α, siegel_uniformization_1 (fun o => e.finite_polynomial_system_estimate u (X o) α) := fun α =>
    (joint_iff_marginals_and_independence.mp (FiniteIndexData.uniformization_comp_1 (e.prime_system_estimate u) X hX)).1 α
  have hL : (siegel_family_product e J u).Y X = pointwise_sum_mem (Finset.univ : Finset σ).toList p := rfl
  have hR : (Inv_100.wei_100 (reindex_pair_coordinates e J u)).Y (fun o => filtration_estimate_of_indep e Q (X o)) =
      pointwise_sum_mem (Finset.univ : Finset (Pl ⊕ h_arg_11590)).toList
        (fun k => (reindex_pair_coordinates e J u k).Y (fun o => filtration_estimate_of_indep e Q (X o) k)) := rfl
  have hind : ∀ k, Indep (fun o (β : {β // eval_sum_elim_eq_algebra_map_mul e β = k}) => X o β) (fun o (β : {β // ¬ eval_sum_elim_eq_algebra_map_mul e β = k}) => X o β) :=
    fun k => siegel_uniformization_1.alg_100 (FiniteIndexData.uniformization_comp_1
      (FiniteIndexData.uniform_fibers_of_equiv (Equiv.piEquivPiSubtypeProd (fun β => eval_sum_elim_eq_algebra_map_mul e β = k) fun α => ZMod (Q α))) X hX)
  have hm : ∀ α, (p α).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun α => (J α).mean _ (hU α)
  have combine_arithmetic_bounds : ∀ k α, eval_sum_elim_eq_algebra_map_mul e α = k → bou_100 (fun o (β : {β // eval_sum_elim_eq_algebra_map_mul e β = k}) => X o β) (p α) := fun k α hk =>
    bou_100.mono ((J α).fix _ (hU α)) fun ω ω' h =>
      polynomial_estimate_congr e u (X ω) (X ω') α fun β hβ => congrFun h ⟨β, hβ.trans hk⟩
  have hout : ∀ k α, eval_sum_elim_eq_algebra_map_mul e α ≠ k → bou_100 (fun o (β : {β // ¬ eval_sum_elim_eq_algebra_map_mul e β = k}) => X o β) (p α) := fun k α hk =>
    bou_100.mono ((J α).fix _ (hU α)) fun ω ω' h =>
      polynomial_estimate_congr e u (X ω) (X ω') α fun β hβ => congrFun h ⟨β, by rw [hβ]; exact hk⟩
  rw [hL, hR, vanishing_family_sum_estimate p (eval_sum_elim_eq_algebra_map_mul e) _ _ hind hm combine_arithmetic_bounds hout _ (Finset.nodup_toList _) _
    (fun i _ => Finset.mem_toList.mpr (Finset.mem_univ _))]
  apply pointwise_sum_congr
  intro k _
  have hnd : ((Finset.univ : Finset σ).toList.filter fun i => decide (eval_sum_elim_eq_algebra_map_mul e i = k)).Nodup :=
    (Finset.nodup_toList _).filter _
  rcases k with π | j
  · rw [pointwise_sum_pair hnd (upper_ne_lower e π) (fun i => by simp [endpoint_index_inl_iff]) p]
    show _ = prime_power_fiber_scaling_finset_sum Finset.univ (fun i : Fin 2 => (J (pair_coordinate e π i)).Y
      (fun o => variable_change_equiv.finite_polynomial_system_estimate u (fun i => X o (pair_coordinate e π i)) i))
    rw [sum_univ_fin_two]
    congr 1
    · show (J (e.up π)).Y _ = (J (e.up π)).Y _
      congr 1
      funext o
      have h1 := variable_change_equiv.system_estimate_up u (fun i => X o (pair_coordinate e π i)) ()
      rw [e.system_estimate_up]
      exact h1.symm
    · show (J (e.lo π)).Y _ = (J (e.lo π)).Y _
      congr 1
      funext o
      have h1 := variable_change_equiv.box_update_apply_of_inactive u (fun i => X o (pair_coordinate e π i)) 1 (by
        rintro ⟨x, h⟩
        cases x
        have h0 : (variable_change_equiv.up () : Fin 2) = 0 := rfl
        rw [h0] at h
        exact absurd h (by decide))
      rw [e.box_update_apply_of_inactive u (X o) _ (not_torus_lower e π)]
      exact h1.symm
  · rw [pointwise_sum_singleton hnd (a := e (.inr j)) (fun i => by simp [endpoint_index_inr_iff]) p]
    show (J (e (.inr j))).Y _ = (J (e (.inr j))).Y _
    congr 1
    funext o
    exact e.box_update_apply_of_inactive u (X o) _ (not_torus_inr e j)

theorem uniform_box_endpoint_bound (e : endpoint_order_condition Pl h_arg_11590 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, Inv_100 w (ZMod (Q α)))
    {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) (X : characteristic_locus → Box Q)
    (hX : siegel_uniformization_1 X) :
    (FiniteIndexData.has_100 hν pt t R fun v => siegel_family_product e J (ν v)).Y X =
      (FiniteIndexData.has_100 hν pt t R fun v => Inv_100.wei_100 (reindex_pair_coordinates e J (ν v))).Y (fun o => filtration_estimate_of_indep e Q (X o)) := by
  show FiniteIndexData.siegel_family_value hν pt t R _ X = FiniteIndexData.siegel_family_value hν pt t R _ _
  unfold FiniteIndexData.siegel_family_value FiniteIndexData.wei_102
  simp only [product_family_endpoint_eval e J _ X hX]

end h_arg_5866

section Range

theorem filtration_level_mono_1 {L : Type} [CompleteValuedLattice L] {x : Mri_100 L} {R R'' : ℝ} (hx : filtration_level_condition x R) (hR : R ≤ R'') :
    filtration_level_condition x R'' := by
  refine ⟨eq_top_iff.mpr ?_, fun a ha => hx.2 a (by linarith)⟩
  rw [← hx.1]
  exact x.anti (by linarith)

theorem filtration_level_add {L : Type} [CompleteValuedLattice L] {x y : Mri_100 L} {R R' : ℝ} (hx : filtration_level_condition x R) (hy : filtration_level_condition y R') :
    filtration_level_condition (x ⊞₂ y) (R + R') := by
  refine ⟨?_, ?_⟩
  · rw [Mri_100.sum_step_eq_finset_sup]
    refine eq_top_iff.mpr (le_iInf₂ fun c' hc' => ?_)
    refine le_trans ?_ (le_iSup _ (-R))
    rw [hx.1, top_inf_eq]
    have hc : c' - -R ≤ -R' := by
      simp only [Set.mem_Iio] at hc'
      linarith
    have h1 : y.step (-R') ≤ y.step (c' - -R) := y.anti hc
    rw [hy.1] at h1
    exact h1
  · intro a ha
    rw [Mri_100.sum_step_eq_finset_sup]
    refine eq_bot_iff.mpr ((iInf₂_le ((R + R' + a) / 2) (by simp only [Set.mem_Iio]; linarith)).trans ?_)
    refine iSup_le fun b => ?_
    by_cases hb : R < b
    · rw [hx.2 b hb, bot_inf_eq]
    · rw [not_lt] at hb
      rw [hy.2 _ (by linarith), inf_bot_eq]

end Range

section AdmissibleSequenceBounds

theorem witt_complexity_div_scale {sc : RationalUltrascale} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc q a) {ρ : ℝ}
    (hρ : sc.G ≤ ρ) : FiniteIndexData.wit_102 J.toEquivariantApproximation.toInv_100 ρ (2 * sc.e) := by
  intro Y hY
  obtain ⟨y, hy, hd⟩ := J.toEquivariantApproximation.approx Y hY
  exact ⟨y, filtration_level_mono_1 hy.range hρ, hd.trans (by linarith [sc.ramification_index_pos])⟩

theorem siegel_product_stability {sc : RationalUltrascale} {Q : Fin 2 → ℕ} [∀ i, NeZero (Q i)] {a : Fin 2 → ℕ → ℝ → ℝ≥0}
    (J : ∀ i, w.InvariantPairApproximation sc (Q i) (a i)) (u : ℤ) {ρ : ℝ} (hρ : 2 * sc.G ≤ ρ) :
    FiniteIndexData.wit_102 (siegel_family_product variable_change_equiv (fun i => (J i).toEquivariantApproximation.toInv_100) u) ρ (2 * sc.e) := by
  intro Y hY
  have hU : ∀ i, siegel_uniformization_1 (fun o => variable_change_equiv.finite_polynomial_system_estimate u (Y o) i) := fun i =>
    (joint_iff_marginals_and_independence.mp (FiniteIndexData.uniformization_comp_1 (variable_change_equiv.prime_system_estimate u) Y hY)).1 i
  choose y hy hd using fun i => (J i).toEquivariantApproximation.approx _ (hU i)
  refine ⟨prime_power_fiber_scaling_finset_sum Finset.univ y, ?_, ?_⟩
  · rw [sum_univ_fin_two]
    exact filtration_level_mono_1 (filtration_level_add (hy 0).range (hy 1).range) (by linarith)
  · show dist (prime_power_fiber_scaling_finset_sum Finset.univ y)
      (prime_power_fiber_scaling_finset_sum Finset.univ fun i => (J i).toEquivariantApproximation.Y fun o => variable_change_equiv.finite_polynomial_system_estimate u (Y o) i) ≤ _
    refine (dist_finset_sum_le_sum_dist_1 _ _ _).trans ?_
    rw [Fin.sum_univ_two]
    linarith [hd 0, hd 1]

end AdmissibleSequenceBounds

theorem mul_inv_pow_le_inv_pow (T : ℝ) (hT : 100 ≤ T) {c₁ c : ℕ} (hc : c₁ + 4 ≤ c) : 12 * T * (T ^ c)⁻¹ ≤ (T ^ c₁)⁻¹ := by
  have adj_101 : 0 < T := by linarith
  have ten_101 : T ^ (c₁ + 4) ≤ T ^ c := pow_le_pow_right₀ (by linarith) hc
  have polynomial_relation_iff : 100 * T ≤ T ^ 2 := by nlinarith
  have integral_base_eq : T ^ 2 ≤ T ^ 4 := by
    rw [show T ^ 4 = T ^ 2 * T ^ 2 by ring]
    nlinarith
  have h12 : 12 * T ≤ T ^ 4 := by linarith
  have height_bound_prod : T ^ c₁ * (12 * T) ≤ T ^ c := by
    calc T ^ c₁ * (12 * T) ≤ T ^ c₁ * T ^ 4 := by gcongr
      _ = T ^ (c₁ + 4) := by ring
      _ ≤ T ^ c := ten_101
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

end ExtendedRiemannHypothesis_1.ModularBlockMeasures
