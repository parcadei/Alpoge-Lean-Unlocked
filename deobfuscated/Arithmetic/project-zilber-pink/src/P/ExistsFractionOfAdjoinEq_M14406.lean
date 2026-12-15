import P.SumPullbackEqOfBilinearFormEq_M48642

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.LT
open Matrix Finset finite_scale_index.Lie CartanMatrix
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {M : Matrix ι ι ℤ} {M' : Matrix κ κ ℤ}
  {F : Matrix κ ι ℤ} {u u' v p q : ι → ℤ} {y z : κ → ℤ} {N : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) →ₗ[ℤ] ℚ} {N' : (κ → ℤ) →ₗ[ℤ] (κ → ℤ) →ₗ[ℤ] ℚ}

def mul_pow_add_sq_le : Fin 24 → Fin 4 → ℤ := ![![-1, -2, -1, -1], ![-1, -1, -1, -1], ![-1, -1, -1, 0], ![-1, -1, 0, -1], ![-1, -1, 0, 0], ![-1, 0, 0, 0],
  ![0, -1, -1, -1], ![0, -1, -1, 0], ![0, -1, 0, -1], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1],
  ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 1, 0, 1], ![0, 1, 1, 0], ![0, 1, 1, 1],
  ![1, 0, 0, 0], ![1, 1, 0, 0], ![1, 1, 0, 1], ![1, 1, 1, 0], ![1, 1, 1, 1], ![1, 2, 1, 1]]
theorem exists_integral_parity_lift : (D 4).det ≠ 0 ∧ Function.Injective mul_pow_add_sq_le ∧ (∀ t, mul_pow_add_sq_le t ⬝ᵥ D 4 *ᵥ mul_pow_add_sq_le t = 2) ∧
    ∀ t : Fin 4 → ZMod 2, ∃ s : Fin 4 → Fin 3, (∀ a, ((s a : ℤ) : ZMod 2) = t a) ∧
      (fun a => (s a : ℤ)) ⬝ᵥ D 4 *ᵥ (fun a => (s a : ℤ)) ≤ 4 := by decide +kernel
theorem exists_paired_root_vectors : ∀ m ∈ Fintype.piFinset fun _ : Fin 4 => Icc (-1 : ℤ) 1, m 0 ≠ 0 → (∀ t, |mul_pow_add_sq_le t ⬝ᵥ m| ≤ 1) →
    6 ≤ #{t | mul_pow_add_sq_le t ⬝ᵥ m = 1} ∧ ∃ s, mul_pow_add_sq_le s ⬝ᵥ m = 1 ∧ ∃ t, mul_pow_add_sq_le t ⬝ᵥ m = 1 ∧ (mul_pow_add_sq_le s + mul_pow_add_sq_le t) ⬝ᵥ D 4 *ᵥ (mul_pow_add_sq_le s + mul_pow_add_sq_le t) = 4 := by decide +kernel
section
omit [DecidableEq ι] [DecidableEq κ]
theorem mem_graded_generators_iff : F * M * Fᵀ = M' ↔ ∀ a b, F a ⬝ᵥ M *ᵥ F b = M' a b := by
  rw [Matrix.mul_assoc]; exact Matrix.ext_iff.symm
variable (g : F * M * Fᵀ = M')
include g
theorem projective_matrix_relation (z : κ → ℤ) : F *ᵥ M *ᵥ (z ᵥ* F) = M' *ᵥ z := by rw [← mulVec_transpose, mulVec_mulVec, mulVec_mulVec, g]
theorem bilinear_form_change_basis (y z : κ → ℤ) : y ᵥ* F ⬝ᵥ M *ᵥ (z ᵥ* F) = y ⬝ᵥ M' *ᵥ z := by rw [← dotProduct_mulVec, projective_matrix_relation g]
theorem eq_of_transfer_invariant (n : ∀ z, M' *ᵥ z = 0 → z = 0) : Function.Injective F.vecMulLinear ∧ Fintype.card κ ≤ Fintype.card ι := by
  have : Function.Injective F.vecMulLinear := (injective_iff_map_eq_zero _).2 fun z e => n z (by
    rw [← projective_matrix_relation g, show z ᵥ* F = 0 from e, mulVec_zero, mulVec_zero])
  exact ⟨this, by simpa using LinearMap.finrank_le_finrank_of_injective this⟩
end
theorem analytic_complexity_bound (z : Fin 4 → ℤ) : D 4 *ᵥ z = 0 → z = 0 := eq_zero_of_mulVec_eq_zero exists_integral_parity_lift.1
variable (M N F p) in
def power_series_evaluation_condition (u : ι → ℤ) : Prop := (∃ z, u = p + M *ᵥ (z ᵥ* F)) ∧ N u u = 1
variable (M) in
abbrev finite_witnesses_for_derivation_defect_drop := power_series_evaluation_condition M (1 : Matrix ι ι ℤ)
omit [DecidableEq κ] in
theorem power_series_evaluation_condition.tendsto_of_flat_valuation_transfer (a : power_series_evaluation_condition M F p N u) : finite_witnesses_for_derivation_defect_drop M p N u := ⟨a.1.elim fun z e => ⟨_, (vecMul_one (z ᵥ* F)).symm ▸ e⟩, a.2⟩
omit [DecidableEq ι] [DecidableEq κ] in
theorem power_series_evaluation_condition.exi_106 (e : (2 : ℤ) • p = M *ᵥ (y ᵥ* F)) (a : power_series_evaluation_condition M F p N u) : power_series_evaluation_condition M F p N (-u) := ⟨a.1.elim fun z k => ⟨-z - y, by
  rw [sub_vecMul, neg_vecMul, mulVec_sub, mulVec_neg, ← e, k, two_smul]; abel⟩, by simpa using a.2⟩
variable (M) in
def SelfAdjointLieProjection : Prop := Mᵀ = M ∧ (∃ g : Fin 4 → ι, M.submatrix g g = D 4) ∧ (Fintype.card ι ≤ 7 → WeightedColumnData M 0 23) ∧
  ((∃ y p, M *ᵥ y = (2 : ℤ) • p ∧ y ⬝ᵥ p = 2) ∨ Fintype.card ι ≤ 7 ∧ WeightedColumnData M 13 18 ∧ (M.map (Int.cast : ℤ → ZMod 2)).rank ≤ 6)
theorem SelfAdjointLieProjection.fg_adjoin_and_is_transcendence_basis (e : κ ≃ ι) (h : SelfAdjointLieProjection M) : SelfAdjointLieProjection (M.submatrix e e) := by
  have k : ∀ v, M.submatrix e e *ᵥ (v ∘ e) = (M *ᵥ v) ∘ e := fun v => by
    rw [submatrix_mulVec_equiv, Function.comp_assoc, e.self_comp_symm, Function.comp_id]
  have t : ∀ a b, WeightedColumnData M a b → WeightedColumnData (M.submatrix e e) a b := fun a b ⟨θ, Y, t1, t2⟩ => ⟨θ ∘ e, fun i => Y (e i) ∘ e,
    by rw [k, comp_equiv_dotProduct_comp_equiv, t1], fun i => (t2 (e i)).imp_right fun l o => ⟨by
      rw [k, (l o).1]; ext j; simp [Pi.single_apply], (l o).2⟩⟩
  obtain ⟨s, ⟨g, a⟩, b, c⟩ := h
  rw [← Fintype.card_congr e] at b c
  exact ⟨by rw [transpose_submatrix, s], ⟨e.symm ∘ g, a ▸ Matrix.ext fun i j => by simp⟩, fun l => t _ _ (b l),
    c.imp (fun ⟨y, p, l, o⟩ => ⟨y ∘ e, p ∘ e, by rw [k, l]; rfl, by rw [comp_equiv_dotProduct_comp_equiv, o]⟩)
      fun c => ⟨c.1, t _ _ c.2.1, (rank_submatrix (M.map _) e e).trans_le c.2.2⟩⟩
theorem type_d_self_adjoint_projection {r : ℕ} (h : 4 ≤ r) : SelfAdjointLieProjection (D r) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h
  refine ⟨D_transpose _, ⟨Fin.natAdd r, Matrix.ext fun i j => ?_⟩, fun l => ?_, .inl ⟨Pi.single (Fin.natAdd r 2) 1 -
    Pi.single (Fin.natAdd r 3) 1, Pi.single (Fin.natAdd r 2) 1 - Pi.single (Fin.natAdd r 3) 1, funext fun i => ?_, by simp⟩⟩
  · rw [submatrix_apply, cartan_type_d_apply _ _ h, cartan_type_d_apply i j (by decide), Fin.val_natAdd, Fin.val_natAdd]
    exact if_congr (by omega) rfl (if_congr (by omega) rfl rfl)
  · obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by rw [Fintype.card_fin] at l; omega
    exacts [⟨![1, 2, 1, 1], ![![12, 12, 6, 6], 0, ![6, 12, 12, 6], ![6, 12, 6, 12]], by decide⟩,
      ⟨![1, 2, 2, 1, 1], ![![12, 12, 12, 6, 6], 0, 0, ![6, 12, 18, 15, 9], ![6, 12, 18, 9, 15]], by decide⟩,
      ⟨![1, 2, 2, 2, 1, 1], ![![12, 12, 12, 12, 6, 6], 0, 0, 0, ![6, 12, 18, 24, 18, 12], ![6, 12, 18, 24, 12, 18]], by decide⟩,
      ⟨![1, 2, 2, 2, 2, 1, 1], ![![12, 12, 12, 12, 12, 6, 6], 0, 0, 0, 0, ![6, 12, 18, 24, 30, 21, 15], ![6, 12, 18, 24, 30, 15, 21]], by decide⟩]
  · simp only [mulVec_sub, mulVec_single_one, Pi.sub_apply, col_apply, cartan_type_d_apply _ _ h, Pi.smul_apply, Pi.single_apply, Fin.ext_iff,
      Fin.val_natAdd, smul_eq_mul, show (2 : Fin 4).1 = 2 from rfl, show (3 : Fin 4).1 = 3 from rfl]
    grind
theorem lie_projection_bound_mono {r : ℕ} {M : Matrix (Fin r) (Fin r) ℤ} (h : Is M E₆ ∨ Is M E₇ ∨ (4 ≤ r ∧ Is M (D r))) : SelfAdjointLieProjection M := by
  have k : ∀ s (B : Matrix (Fin s) (Fin s) ℤ), Is M B → SelfAdjointLieProjection B → SelfAdjointLieProjection M := fun s B ⟨e, a⟩ t => by
    convert t.fg_adjoin_and_is_transcendence_basis e; rw [← a]; simp
  rcases h with h | h | h
  exacts [k _ _ h ⟨by decide, ⟨![1, 3, 2, 4], by decide⟩, fun _ => ⟨![1, 2, 2, 3, 2, 1], ![![16, 12, 20, 24, 16, 8], 0, 0, 0, 0, ![8, 12, 16, 24, 20, 16]], by decide⟩,
      .inr ⟨by simp, ⟨![1, 2, 2, 3, 2, 1], ![![16, 12, 20, 24, 16, 8], 0, 0, 0, 0, ![8, 12, 16, 24, 20, 16]], by decide⟩, rank_le_width _⟩⟩,
    k _ _ h ⟨by decide, ⟨![1, 3, 2, 4], by decide⟩, fun _ => ⟨![2, 2, 3, 4, 3, 2, 1], ![0, 0, 0, 0, 0, 0, ![12, 18, 24, 36, 30, 24, 18]], by decide⟩,
      .inr ⟨by simp, ⟨![2, 2, 3, 4, 3, 2, 1], ![0, 0, 0, 0, 0, 0, ![12, 18, 24, 36, 30, 24, 18]], by decide⟩,
        (congrArg rank (show _ = (E₇.map Int.cast).submatrix id Fin.castSucc * of fun (i : Fin 6) (j : Fin 7) =>
          if i.1 = j.1 ∨ j.1 = 6 ∧ i.1 % 3 = 1 then (1 : ZMod 2) else 0 by decide)).trans_le
          ((rank_mul_le_left _ _).trans (rank_le_width _))⟩⟩, k _ _ h.2 (type_d_self_adjoint_projection h.1)]

namespace PositiveDefiniteLatticeData
variable (h : PositiveDefiniteLatticeData M N)
include h
theorem inj (v : ι → ℤ) (e : M *ᵥ v = 0) : v = 0 := by_contra fun n => by simpa [e] using h.pos v n
theorem exists_fraction_of_adjoin_eq (t : SelfAdjointLieProjection M) (r : LocalPeriodChart M v) : ∃ β : Matrix (Fin 4) ι ℤ, β * M * βᵀ = D 4 ∧ β 0 = v :=
  let ⟨g, a⟩ := t.2.1
  h.arithmetic_projector_induction (P := fun v => ∃ β : Matrix (Fin 4) ι ℤ, β * M * βᵀ = D 4 ∧ β 0 = v) (fun _ i ⟨β, b, c⟩ => ⟨fun a => cusp_norm_bounds M i (β a),
    mem_graded_generators_iff.2 fun a a' => (h.sum_100 i _ _).trans (mem_graded_generators_iff.1 b a a'), congrArg _ c⟩) ⟨fun a => Pi.single (g a) 1,
    mem_graded_generators_iff.2 fun i j => by simp [← a], rfl⟩ r
theorem exists_large_period_chart_family (t : SelfAdjointLieProjection M) : 4 ≤ Fintype.card ι ∧ ∃ T : Finset (ι → ℤ), 24 ≤ #T ∧ ∀ v ∈ T, LocalPeriodChart M v := by
  obtain ⟨β, b, -⟩ := h.exists_fraction_of_adjoin_eq t (projector_single_of_mem (t.2.1.choose 0))
  exact ⟨(eq_of_transfer_invariant b analytic_complexity_bound).2, univ.image (β.vecMulLinear ∘ mul_pow_add_sq_le),
    (card_fin 24).ge.trans (card_image_of_injective _ ((eq_of_transfer_invariant b analytic_complexity_bound).1.comp exists_integral_parity_lift.2.1)).ge,
    forall_mem_image.2 fun s _ => h.local_period_chart ((bilinear_form_change_basis b _ _).trans (exists_integral_parity_lift.2.2.1 s))⟩
theorem exists_norm_four_vector (t : SelfAdjointLieProjection M) (m : integer_weight_condition M p) (n : p ≠ 0) : (∃ T : Finset (ι → ℤ), 6 ≤ #T ∧ ∀ v ∈ T, LocalPeriodChart M v ∧ v ⬝ᵥ p = 1) ∧
    ∃ y, y ⬝ᵥ M *ᵥ y = 4 ∧ y ⬝ᵥ p = 2 := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  obtain ⟨β, b, c⟩ := h.exists_fraction_of_adjoin_eq t (projector_single_of_mem i)
  have r := fun s => h.local_period_chart ((bilinear_form_change_basis b _ _).trans (exists_integral_parity_lift.2.2.1 s))
  obtain ⟨k, s, s1, s', s2, mul_vec_eq_zero_of_det_ne_zero⟩ := exists_paired_root_vectors (β *ᵥ p) (Fintype.mem_piFinset.2 fun a => mem_Icc.2 (abs_le.1 (m _ (h.local_period_chart
    ((mem_graded_generators_iff.1 b a a).trans (D_diag 4 a)))))) (by simpa [mulVec, c] using n) fun s => dotProduct_mulVec _ β p ▸ m _ (r s)
  exact ⟨⟨image (β.vecMulLinear ∘ mul_pow_add_sq_le) _, k.trans (card_image_of_injective _ ((eq_of_transfer_invariant b analytic_complexity_bound).1.comp exists_integral_parity_lift.2.1)).ge,
    forall_mem_image.2 fun s e => ⟨r s, (dotProduct_mulVec _ β p).symm.trans (mem_filter.1 e).2⟩⟩, _, (bilinear_form_change_basis b _ _).trans mul_vec_eq_zero_of_det_ne_zero,
    by rw [← dotProduct_mulVec, add_dotProduct, s1, s2]; rfl⟩
theorem ske_100 (a : finite_witnesses_for_derivation_defect_drop M p N u) (b : finite_witnesses_for_derivation_defect_drop M p N u') (c : u ≠ u') (d : u ≠ -u') : N u u' = 0 := by
  obtain ⟨⟨z, e⟩, a⟩ := a
  obtain ⟨⟨z', e'⟩, b⟩ := b
  have k := h.pairing_mul_vec_eq_dot (z' ᵥ* 1 - z ᵥ* 1) u
  rw [mulVec_sub, ← add_sub_add_left_eq_sub _ _ p, ← e, ← e', map_sub, a] at k
  have shifted_commutator_sandwich_eq_zero := h.padic_norm_nat_cast_pos (sub_ne_zero.2 c)
  have mul_106 := h.padic_norm_nat_cast_pos (sub_ne_zero.2 d)
  simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, h.adjoint_commutator_estimate u' u, a, b] at shifted_commutator_sandwich_eq_zero mul_106
  generalize _ ⬝ᵥ u = t at k
  obtain rfl : t = -1 := by
    have : t < 0 ∧ -2 < t := by exact_mod_cast (⟨by linarith, by linarith⟩ : (t : ℚ) < 0 ∧ (-2 : ℚ) < t)
    omega
  simpa using k
theorem card_orthogonal_set_le (exi_136 : ∀ q, N q q ≤ 1 → q = 0) (rk : (M.map (Int.cast : ℤ → ZMod 2)).rank ≤ 6) {β : Matrix (Fin 4) ι ℤ}
    (b : β * M * βᵀ = D 4) (S : Finset (ι → ℤ)) (s : ∀ v ∈ S, LocalPeriodChart M v ∧ β *ᵥ M *ᵥ v = 0) : #S ≤ 6 := by
  classical
  let c := Int.castRingHom (ZMod 2)
  have k : ∀ v, c ∘ (M *ᵥ v) = 0 → v ⬝ᵥ M *ᵥ v ≤ 4 → v = 0 := fun v e l => by
    choose q hq using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (congrFun e i)
    replace hq : M *ᵥ v = (2 : ℤ) • q + (0 : ℤ) • q := (funext hq).trans (by rw [zero_smul, add_zero]; rfl)
    have := h.sq_le_sum_norm_pow_sq 2 0 q q
    rw [← hq, h.definable_coordinate_bounds] at this
    exact h.inj v (by rw [hq, exi_136 q (by qify at l; push_cast at this l; linarith)]; simp)
  have mv : ∀ {a : Type} (A : Matrix a ι ℤ) v, c ∘ (A *ᵥ v) = A.map c *ᵥ c ∘ v := fun A v => funext (c.map_mulVec A v)
  have r : (β.map c * M.map c).rank = 4 := (vecMul_injective_iff.1 ((injective_iff_map_eq_zero (vecMulLinear _)).2 fun t e => by
    obtain ⟨s, s1, s2⟩ := exists_integral_parity_lift.2.2.2 t
    obtain rfl : c ∘ (fun a => (s a : ℤ)) = t := funext s1
    rw [(injective_iff_map_eq_zero _).1 (eq_of_transfer_invariant b analytic_complexity_bound).1 _ (k _ ?_ ((bilinear_form_change_basis b _ _).trans_le s2))]
    · exact funext fun _ => map_zero c
    rw [← h.homogeneous_eval_ne_zero_and_place, vecMulLinear_apply, vecMul_vecMul, ← e, ← Matrix.map_mul]
    exact funext (c.map_vecMul _ _))).rank_matrix
  have d := LinearMap.finrank_range_add_finrank_ker ((β.map c).mulVecLin.domRestrict (LinearMap.range (M.map c).mulVecLin))
  rw [LinearMap.range_domRestrict, ← LinearMap.range_comp, ← mulVecLin_mul, show Module.finrank _ _ = 4 from r] at d
  let ψ : S → LinearMap.ker ((β.map c).mulVecLin.domRestrict (LinearMap.range (M.map c).mulVecLin)) := fun v =>
    ⟨⟨c ∘ (M *ᵥ v.1), _, (mv M _).symm⟩, (mv β _).symm.trans (by rw [(s _ v.2).2]; exact funext fun _ => map_zero c)⟩
  have nm := fun v : S => h.period_quadratic_form_eq_two (s _ v.2).1
  have := card_le_mul_card_image_of_maps_to (f := ψ) (s := univ) (t := univ.erase 0) (fun v _ => mem_erase.2 ⟨fun e => by
    simpa [k v (congrArg (·.1.1) e) (by simp [nm])] using nm v, mem_univ _⟩) 2 fun a _ => by
    obtain e | ⟨v, e⟩ := em' (∃ v, ψ v = a)
    · exact (card_eq_zero.2 (filter_eq_empty_iff.2 fun v _ k => e ⟨v, k⟩)).trans_le zero_le_two
    refine (card_le_card_of_injOn (t := {v.1, -v.1}) Subtype.val (fun w o => ?_) Subtype.val_injective.injOn).trans card_le_two
    have o : ∀ i, c ((M *ᵥ w.1) i) = c ((M *ᵥ v.1) i) :=
      congrFun (congrArg (·.1.1) ((mem_filter.1 o).2.trans e.symm))
    rcases le_total 0 (w.1 ⬝ᵥ M *ᵥ v.1) with l | l
    · exact mem_insert.2 (.inl (sub_eq_zero.1 (k _ (funext fun i => by simp [mulVec_sub, o, -eq_intCast]) (by
        simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, nm, h.bounded_polynomial_projection v.1 w.1]; omega))))
    · exact mem_insert_of_mem (mem_singleton.2 (add_eq_zero_iff_eq_neg.1 (k _ (funext fun i => by
        simp [mulVec_add, o, CharTwo.add_self_eq_zero, -eq_intCast])
        (by simp only [mulVec_add, add_dotProduct, dotProduct_add, nm, h.bounded_polynomial_projection v.1 w.1]; omega))))
  rw [card_erase_of_mem (mem_univ _), card_univ, card_univ, Fintype.card_coe, Module.card_eq_pow_finrank (K := ZMod 2),
    ZMod.card] at this
  have := Nat.pow_le_pow_right two_pos (Nat.le_of_add_le_add_left (c := 2) (d.trans_le rk))
  omega
variable (h' : PositiveDefiniteLatticeData M' N')
include h'
theorem gram_pairing_constraint {η : Matrix κ ι ℤ} {t : ℚ} (a : ∀ i j, N (η j) (η i) = M' i j * t) (b : ∀ i, N p (η i) = z i * t)
    (c : ∀ i, ∃ v, LocalPeriodChart M v ∧ v ⬝ᵥ η i = 2) (d : y ⬝ᵥ M' *ᵥ y = 4) (e : y ⬝ᵥ z = 2)
    (o : N p p = 1 ∨ N p p ≤ 3 / 2 ∧ ∀ q, N q q ≤ 1 → q = 0) : t = 1 ∧ ∃ F : Matrix κ ι ℤ, (∀ i, LocalPeriodChart M (F i) ∧ η i = M *ᵥ F i) ∧
      F * M * Fᵀ = M' ∧ (N p p = 1 → (2 : ℤ) • p = M *ᵥ (y ᵥ* F)) := by
  have s : ∀ (q : ι → ℤ) (z : κ → ℤ), (∀ i, N q (η i) = z i * t) → N q (y ᵥ* η) = (y ⬝ᵥ z : ℤ) * t := fun q z k => by
    simp only [vecMul_eq_sum, map_sum, map_smul, k]
    simp [dotProduct, sum_mul, mul_assoc]
  have k := h.sq_le_sum_norm_pow_sq 2 (-1) p (y ᵥ* η)
  rw [s p z b, s _ (y ᵥ* M') (fun i => (h.adjoint_commutator_estimate _ _).trans (s _ _ fun j => a j i)), h'.homogeneous_eval_ne_zero_and_place, d, e] at k
  push_cast at k
  have com_109 := (h.o153732 _).trans_eq k
  choose F f1 f2 using c
  have l := fun i => h.sq_le_sum_norm_pow_sq 1 (-1) (η i) (M *ᵥ F i)
  simp only [a, h.pairing_mul_vec_eq_dot, f2, h.period_quadratic_form_eq_two (f1 _), h'.operator_relations_of_anticommutation.two, one_smul, neg_smul, ← sub_eq_add_neg] at l
  push_cast at l
  have m : ∀ i, η i - M *ᵥ F i = 0 := fun i => o.elim (fun o => h.exists_bounded_local_ideal_expansion (by linarith [l i])) fun o => o.2 _ (by linarith [l i, o.1])
  obtain ⟨i, -⟩ := Function.ne_iff.1 (show y ≠ 0 from fun n => by simp [n] at e)
  obtain rfl : t = 1 := by have := l i; rw [m, map_zero] at this; linarith
  replace m := fun i => sub_eq_zero.1 (m i)
  refine ⟨rfl, of F, fun i => ⟨f1 i, m i⟩, mem_graded_generators_iff.2 fun i j => ?_, fun n => ?_⟩
  · have := a i j
    rw [m, m, h.pairing_mul_vec_eq_dot, mul_one] at this
    exact_mod_cast this
  · have := h.exists_bounded_local_ideal_expansion (k.trans_le (by linarith))
    rw [neg_one_smul, add_neg_eq_zero] at this
    simp only [this, vecMul_eq_sum, mulVec_sum, mulVec_smul, m]; rfl
variable (g : F * M * Fᵀ = M')
include g
theorem exists_ring_model_of_galois_rat_func (n : N p p = 1) (f : F *ᵥ p ≠ 0) (r : LocalPeriodChart M' z) :
    ∃ u u', power_series_evaluation_condition M F p N u ∧ power_series_evaluation_condition M F p N u' ∧ M *ᵥ (z ᵥ* F) = u - u' := by
  have st : ∀ u z, power_series_evaluation_condition M F p N u → LocalPeriodChart M' z → power_series_evaluation_condition M F p N (u - (z ⬝ᵥ F *ᵥ u) • M *ᵥ (z ᵥ* F)) := fun u z ⟨⟨y, e⟩, a⟩ r =>
    ⟨⟨y - (z ⬝ᵥ F *ᵥ u) • z, by rw [sub_vecMul, smul_vecMul, mulVec_sub, mulVec_smul, add_sub, ← e]⟩,
      by rw [dotProduct_mulVec, h.exists_root_reflection_matrix ((bilinear_form_change_basis g _ _).trans (h'.period_quadratic_form_eq_two r)), a]⟩
  obtain ⟨i, f⟩ := Function.ne_iff.1 f
  obtain ⟨u, a, b⟩ := h'.arithmetic_projector_induction (P := fun z => ∃ u, power_series_evaluation_condition M F p N u ∧ z ⬝ᵥ F *ᵥ u ≠ 0) (i := i) (fun z j ⟨u, a, b⟩ =>
    ⟨_, st u _ a (projector_single_of_mem j), by
      rwa [mulVec_sub, mulVec_smul, projective_matrix_relation g, h'.row, single_dotProduct, one_mul, h'.dot_product_row_correction, cusp_map_involutive h'.operator_relations_of_anticommutation.two]⟩)
    ⟨p, ⟨⟨0, by simp⟩, n⟩, by simpa using f⟩ r
  have c := abs_le.1 (h.integer_weight_of_tensor_stabilizer (a.2.trans_lt one_lt_two) _ (h.local_period_chart ((bilinear_form_change_basis g _ _).trans (h'.period_quadratic_form_eq_two r))))
  have d := st u z a r
  rw [← dotProduct_mulVec] at c
  obtain e | e : z ⬝ᵥ F *ᵥ u = 1 ∨ z ⬝ᵥ F *ᵥ u = -1 := by omega
  exacts [⟨_, _, a, d, by simp [e]⟩, ⟨_, _, d, a, by simp [e]⟩]
theorem exists_parity_witness (n : N p p = 1) (f : F *ᵥ p ≠ 0) (e : (2 : ℤ) • p = M *ᵥ (y ᵥ* F)) : ∃ ν, (∃ z, (2 : ℤ) • ν = M *ᵥ (z ᵥ* F)) ∧
    (∀ z, LocalPeriodChart M' z → 2 ∣ z ⬝ᵥ F *ᵥ ν) ∧ ∀ v, LocalPeriodChart M v → 2 ∣ v ⬝ᵥ ν → (∃ z, v = z ᵥ* F) ∨ F *ᵥ M *ᵥ v = 0 := by
  obtain ⟨c, ci⟩ := exists_injective_nat (ι → ℤ)
  obtain ⟨T, t⟩ := ((Set.Finite.pi' fun _ => Set.finite_Icc (-1 : ℤ) 1).subset (t := {u | power_series_evaluation_condition M F p N u ∧ c u < c (-u)})
    fun u a i => abs_le.1 (abs_weight_le_one (h.integer_weight_of_tensor_stabilizer (a.1.2.trans_lt one_lt_two)) i)).exists_finset
  have v0 : ∀ u ∈ T, N u (∑ u ∈ T, u) = 1 := fun u a => by
    rw [map_sum, sum_eq_single_of_mem u a fun w b d => h.ske_100 ((t _).1 a).1.tendsto_of_flat_valuation_transfer ((t _).1 b).1.tendsto_of_flat_valuation_transfer d.symm fun k =>
      ((t _).1 b).2.asymm (by simpa [k] using ((t _).1 a).2), ((t _).1 a).1.2]
  have v1 : ∀ u, power_series_evaluation_condition M F p N u → ∃ k : ℤ, k % 2 = 1 ∧ N u (∑ u ∈ T, u) = k := fun u a =>
    (lt_or_gt_of_ne fun k => by simpa [self_eq_neg.1 (ci k)] using a.2).elim (fun k => ⟨1, rfl, v0 u ((t _).2 ⟨a, k⟩)⟩) fun k =>
      ⟨-1, rfl, by
        simpa only [map_neg, LinearMap.neg_apply, neg_eq_iff_eq_neg, Int.cast_neg, Int.cast_one] using
          v0 _ ((t _).2 ⟨a.exi_106 e, by rwa [neg_neg]⟩)⟩
  have v2 : ∀ u, finite_witnesses_for_derivation_defect_drop M p N u → ¬ power_series_evaluation_condition M F p N u → ∀ w, power_series_evaluation_condition M F p N w → N u w = 0 := fun u a b w d =>
    h.ske_100 a d.tendsto_of_flat_valuation_transfer (fun k => b (k ▸ d)) fun k => b (k ▸ d.exi_106 e)
  have v3 : ∀ u, finite_witnesses_for_derivation_defect_drop M p N u → ¬ power_series_evaluation_condition M F p N u → N u (∑ u ∈ T, u) = 0 := fun u a b =>
    (map_sum _ _ _).trans (sum_eq_zero fun w d => v2 u a b w ((t _).1 d).1)
  refine ⟨∑ u ∈ T, u, sum_induction _ (fun u => ∃ z, (2 : ℤ) • u = M *ᵥ (z ᵥ* F)) (fun _ _ ⟨a, k⟩ ⟨b, l⟩ => ⟨a + b, by
    rw [smul_add, k, l, add_vecMul, mulVec_add]⟩) ⟨0, by simp⟩ fun u a => ((t _).1 a).1.1.elim fun z k => ⟨y + (2 : ℤ) • z, by
    rw [k, smul_add, e, add_vecMul, mulVec_add, smul_vecMul, mulVec_smul]⟩, fun z r => ?_, fun v r d => ?_⟩
  · obtain ⟨u, u', a, b, k⟩ := h.exists_ring_model_of_galois_rat_func h' g n f r
    have := h.definable_coordinate_bounds (z ᵥ* F) (∑ u ∈ T, u)
    rw [k, map_sub, LinearMap.sub_apply, ← dotProduct_mulVec] at this
    obtain ⟨_, _, l⟩ := v1 u a
    obtain ⟨_, _, l'⟩ := v1 u' b
    rw [l, l'] at this; norm_cast at this; omega
  obtain ⟨u, u', a, b, k⟩ := h.exists_ring_model_of_galois_rat_func h (F := 1) (by simp) n (fun z => f (by rw [← one_mulVec p, z, mulVec_zero])) r
  rw [vecMul_one] at k
  have := h.definable_coordinate_bounds v (∑ u ∈ T, u)
  rw [k, map_sub, LinearMap.sub_apply] at this
  by_cases l : power_series_evaluation_condition M F p N u <;> by_cases l' : power_series_evaluation_condition M F p N u'
  · obtain ⟨⟨z, rfl⟩, -⟩ := l
    obtain ⟨⟨z', rfl⟩, -⟩ := l'
    exact .inl ⟨z - z', sub_eq_zero.1 (h.inj _ (by rw [sub_vecMul, mulVec_sub, mulVec_sub, k]; abel))⟩
  · obtain ⟨_, _, l⟩ := v1 u l
    rw [l, v3 _ b l'] at this; norm_cast at this; omega
  · obtain ⟨_, _, l'⟩ := v1 u' l'
    rw [l', v3 _ a l] at this; norm_cast at this; omega
  refine .inr (funext fun i => ?_)
  obtain ⟨w, w', s, s', o⟩ := h.exists_ring_model_of_galois_rat_func h' g n f (projector_single_of_mem i)
  have := h.pairing_mul_vec_eq_dot (Pi.single i 1 ᵥ* F) (u - u')
  rw [o, ← dotProduct_mulVec, single_dotProduct, one_mul] at this
  simpa [k, v2 u a l _ s, v2 u a l _ s', v2 u' b l' _ s, v2 u' b l' _ s'] using this.symm
theorem exists_kernel_vector_detecting_rows (t : WeightedColumnData M' 0 23) (S : Finset (ι → ℤ)) : ∃ ν, F *ᵥ ν = 0 ∧ ∀ v ∈ S, LocalPeriodChart M v → v ⬝ᵥ ν = 0 → ∃ z, v = z ᵥ* F := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert v S _ ih =>
    obtain ⟨ν, a, b⟩ := ih
    by_cases c : LocalPeriodChart M v → v ⬝ᵥ ν = 0 → ∃ z, v = z ᵥ* F
    · exact ⟨ν, a, forall_mem_insert _ _ _ |>.2 ⟨c, b⟩⟩
    push Not at c
    obtain ⟨δ, z, d, e⟩ := h'.exists_local_modular_solution (F *ᵥ M *ᵥ v)
    obtain ⟨ν', k⟩ : ∃ ν', ν' = M *ᵥ (δ • v - z ᵥ* F) := ⟨_, rfl⟩
    refine ⟨(∑ w ∈ S, |w ⬝ᵥ ν'| + 1) • ν + ν', by simp only [mulVec_add, mulVec_smul, a, k, mulVec_sub, projective_matrix_relation g, e]; simp,
      forall_mem_insert _ _ _ |>.2 ⟨fun r o => False.elim ?_, fun w m r o => b w m r (by_contra fun n => ?_)⟩⟩
    · have nm := fun z r => (bilinear_form_change_basis g z z).trans (h'.period_quadratic_form_eq_two r)
      have l := h'.transcendence_under_algebraic_extension t (p := F *ᵥ M *ᵥ v) fun z s => dotProduct_mulVec z F _ ▸ abs_le.2 ⟨le_of_not_gt fun l => c.2.2 (-z)
        ((h.neg_eq_of_pairing_le_neg_two (nm z s) (h.period_quadratic_form_eq_two r) (by omega)).symm.trans (neg_vecMul _ _).symm), le_of_not_gt fun l =>
        c.2.2 z (h.exists_rescaled_parameter_bounds (nm z s) (h.period_quadratic_form_eq_two r) l).symm⟩
      have s := h'.definable_coordinate_bounds z (F *ᵥ M *ᵥ v)
      rw [dotProduct_add, dotProduct_smul, c.2.1, smul_zero, zero_add, k, h.bounded_polynomial_projection, sub_dotProduct, smul_dotProduct, h.period_quadratic_form_eq_two r,
        ← dotProduct_mulVec, sub_eq_zero] at o
      rw [e, ← o, map_smul, LinearMap.smul_apply, zsmul_eq_mul, smul_eq_mul, Int.cast_mul,
        mul_right_inj' (Int.cast_ne_zero.2 d.ne')] at s
      rw [s] at l; norm_num at l
    · have := single_le_sum (f := fun w => |w ⬝ᵥ ν'|) (fun _ _ => abs_nonneg _) m
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, add_eq_zero_iff_eq_neg] at o
      have s := congrArg abs o
      rw [abs_mul, abs_neg] at s
      linarith [le_mul_of_one_le_right (abs_nonneg (∑ w ∈ S, |w ⬝ᵥ ν'| + 1)) (Int.one_le_abs n), le_abs_self (∑ w ∈ S, |w ⬝ᵥ ν'| + 1)]
omit h' g
theorem self_pairing_eq_one_of_not_isomorphic (n : N q q = 1) (m : integer_weight_condition M p) (t : ¬ LieFactorIsomorphism M q p) : N p p = 1 := by
  have o : ∀ m, WeightReflectionOrbit M q m → finite_witnesses_for_derivation_defect_drop M q N (q - m ᵥ* M) := fun m a => ⟨⟨-m, by rw [vecMul_one, mulVec_neg, h.homogeneous_eval_ne_zero_and_place]; rfl⟩, by
    induction a with
    | z => simpa using n
    | s m i _ ih => rw [h.row_update_residual, ← ih, ← h.exists_root_reflection_matrix (p := q - m ᵥ* M) (h.eval_product_coeff_relation i), single_dotProduct, one_mul, h.row]⟩
  have l : ∀ u u', finite_witnesses_for_derivation_defect_drop M q N u → finite_witnesses_for_derivation_defect_drop M q N u' → u ≠ -u' → N u p - N u' p ≤ 1 := fun u u' a b c => by
    by_cases d : u = u'
    · simp [d]
    obtain ⟨v, e⟩ : ∃ v, M *ᵥ v = u - u' := a.1.elim fun z e => b.1.elim fun z' e' => ⟨z ᵥ* 1 - z' ᵥ* 1, by
      rw [mulVec_sub, e, e', add_sub_add_left_eq_sub]⟩
    have k := (congrArg₂ (N · ·) e e).symm.trans (h.definable_coordinate_bounds v (M *ᵥ v))
    rw [← LinearMap.sub_apply, ← map_sub, ← e, h.definable_coordinate_bounds]
    simp only [map_sub, LinearMap.sub_apply, h.adjoint_commutator_estimate u' u, a.2, b.2, h.ske_100 a b d c] at k
    exact_mod_cast (abs_le.1 (m v (h.local_period_chart (by exact_mod_cast k.symm.trans (by norm_num : _ = (2 : ℚ)))))).2
  simp only [LieFactorIsomorphism, not_forall, not_le] at t
  obtain ⟨a, b, a1, evr_100, t⟩ := t
  have e : N (q - b ᵥ* M) p - N (q - a ᵥ* M) p = ((a - b) ⬝ᵥ p : ℤ) := by
    rw [← h.definable_coordinate_bounds, ← LinearMap.sub_apply, ← map_sub, mulVec_sub, h.homogeneous_eval_ne_zero_and_place, h.homogeneous_eval_ne_zero_and_place, sub_sub_sub_cancel_left]
  replace t : (2 : ℚ) ≤ ((a - b) ⬝ᵥ p : ℤ) := by exact_mod_cast t
  have e' : q - a ᵥ* M = -(q - b ᵥ* M) := by_contra fun c => by
    linarith [l _ _ (o b evr_100) (o a a1) fun z => c (by rw [z, neg_neg])]
  have polynomial_family_relation_of_det_bound : ∀ u, finite_witnesses_for_derivation_defect_drop M q N u → finite_witnesses_for_derivation_defect_drop M q N (-u) := fun u => power_series_evaluation_condition.exi_106 (y := a + b) (by
    rw [vecMul_one, ← h.homogeneous_eval_ne_zero_and_place, add_vecMul, two_smul]; linear_combination e')
  have ou := o b evr_100
  rw [e', map_neg, LinearMap.neg_apply] at e
  generalize q - b ᵥ* M = u at *
  have k : ∀ w, finite_witnesses_for_derivation_defect_drop M q N w → N w p = N u p * N w u := fun w c => by
    by_cases d : u = w
    · rw [← d, ou.2, mul_one]
    by_cases d' : u = -w
    · simp [d', c.2]
    have := l _ _ ou (polynomial_family_relation_of_det_bound w c) (by rwa [neg_neg])
    rw [map_neg, LinearMap.neg_apply] at this
    rw [h.adjoint_commutator_estimate w u, h.ske_100 ou c d d']
    linarith [l _ _ ou c d']
  replace k : ∀ i, (p i : ℚ) = N u p * u i := fun i => by
    obtain ⟨w, w', s, s', o⟩ := h.exists_ring_model_of_galois_rat_func h (F := 1) (by simp) n (fun z => by rw [one_mulVec] at z; simp [z] at n) (projector_single_of_mem i)
    have r := h.definable_coordinate_bounds (Pi.single i 1 ᵥ* 1)
    simp only [o, map_sub, LinearMap.sub_apply] at r
    simp only [vecMul_one, single_dotProduct, one_mul] at r
    rw [← r, ← r, k w s, k w' s', mul_sub]
  obtain ⟨i, z⟩ := Function.ne_iff.1 (show u ≠ 0 from fun z => by simpa [z] using ou.2)
  have c : N u p = 1 := le_antisymm ((le_abs_self _).trans ((le_mul_of_one_le_right (abs_nonneg _) (show 1 ≤ |(u i : ℚ)| by
    exact_mod_cast Int.one_le_abs z)).trans (by rw [← abs_mul, ← k]; exact_mod_cast abs_weight_le_one m i))) (by linarith)
  obtain rfl : p = u := funext fun i => Int.cast_injective ((k i).trans (by rw [c, one_mul]))
  exact c
end PositiveDefiniteLatticeData

end finite_scale_index.LT
