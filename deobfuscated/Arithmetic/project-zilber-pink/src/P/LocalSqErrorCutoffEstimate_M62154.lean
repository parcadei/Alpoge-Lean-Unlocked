module

public import P.SquareCornerBounds_M94311

@[expose] public section

open Filter Topology
noncomputable section
namespace Ari_102.Pri_101.IntegerFiltration
open Ari_102.PrimeLocalAnalysis
variable {K : Type} [Field K] {M : Fin_101.{0} K}

section projective_valuation_matrix_condition
variable {e f g : Moc_101 M} {A B : M.Sub Unit}

theorem transform_idempotent_eq_self (he : e * e = e) (h : A ≤ res_100 e) : A.transform_submodule e = A := by
  have fix : ∀ x ∈ A.1, (fun i => e.1 (x i)) = x :=
    fun x hx => funext ((int_102.Sub.mem_idempotent_image_iff_fixed he).1 (h hx))
  exact le_antisymm (int_102.Sub.transform_submodule_le_iff.2 fun x hx => by rw [fix x hx]; exact hx)
    fun x hx => ⟨x, hx, fix x hx⟩

theorem vanishes_iff_le_eval_kernel : A ≤ int_102.Sub.transform_submodule_2 f ⊥ ↔ A.transform_submodule f = ⊥ :=
  (int_102.Sub.transform_submodule_galois_connection f A ⊥).symm.trans le_bot_iff

theorem transformed_submodule_rank_difference_le (f : Moc_101 M) (A B : M.Sub Unit) :
    Con_101.is_term_conditional_prod (L := M.Sub Unit) (A.transform_submodule f) (B.transform_submodule f) ≤ Con_101.is_term_conditional_prod A B := by
  have key : ∀ A B : M.Sub Unit, Con_101.rel (A.transform_submodule f) (B.transform_submodule f) ≤ Con_101.rel A B :=
    fun A B => by
      rw [Con_101.rel_eq_val_sup_sub, Con_101.rel_eq_val_sup_sub, ← int_102.Sub.transform_submodule_sup]
      exact Fin_101.endomorphism_ratio_bound_of_le f le_sup_right
  rw [Con_101.derivation_correction_formula, Con_101.derivation_correction_formula]
  exact add_le_add (key A B) (key B A)

theorem rel_le_controlled_product (A B : M.Sub Unit) : Con_101.rel A B ≤ Con_101.is_term_conditional_prod A B := by
  rw [Con_101.derivation_correction_formula]
  linarith [Con_101.rel_nonneg B A]

theorem finite_rank_measure_of_bot (h : B.transform_submodule g = ⊥) (A : M.Sub Unit) :
    Fin_101.eta_100 (M := M) (A.transform_submodule g) ≤ Con_101.rel A B := by
  have h₁ := Fin_101.submodule_measure_eq_image_add_kernel g A
  have h₂ := Fin_101.ratio_multiplier_mono (inf_le_inf_left A (vanishes_iff_le_eval_kernel.2 h))
  show _ ≤ Fin_101.eta_100 A - Fin_101.eta_100 (A ⊓ B)
  linarith

theorem complement_representation_comparison (he : e * e = e) (f : Moc_101 M) :
    Fin_101.exi_111 (f - e) ≤ Con_101.rel (res_100 f) (res_100 e) + Con_101.rel (res_100 (1 - f)) (res_100 (1 - e)) := by
  have lie_bracket_eq_zero_of_ne : IsIdempotentElem e := he
  rw [show f - e = (1 - e) * f + -(e * (1 - f)) by noncomm_ring]
  refine (Fin_101.rank_add_le_of_sup_le _ _).trans ?_
  rw [Fin_101.minor_rank_neg, ← neg_lt_multiplier_im, ← neg_lt_multiplier_im, im_real_matrix_mul, im_real_matrix_mul]
  exact add_le_add (finite_rank_measure_of_bot (by rw [← im_real_matrix_mul, lie_bracket_eq_zero_of_ne.one_sub_mul_self, support_eq_bot_iff_1]) _)
    (finite_rank_measure_of_bot (by rw [← im_real_matrix_mul, lie_bracket_eq_zero_of_ne.mul_one_sub_self, support_eq_bot_iff_1]) _)

theorem place_transition_measure_bound (f g h : Moc_101 M) : Fin_101.exi_111 (f - h) ≤ Fin_101.exi_111 (f - g) + Fin_101.exi_111 (g - h) := by
  have := Fin_101.rank_add_le_of_sup_le (f - g) (g - h)
  rwa [sub_add_sub_cancel] at this

theorem rank_sub_comm (f g : Moc_101 M) : Fin_101.exi_111 (f - g) = Fin_101.exi_111 (g - f) := by
  rw [← neg_sub, Fin_101.minor_rank_neg]

theorem rank_smul_le (c : K) (f : Moc_101 M) : Fin_101.exi_111 (c • f) ≤ Fin_101.exi_111 f :=
  Fin_101.ratio_multiplier_mono (int_102.Sub.transform_smul_le c f ⊤)
end projective_valuation_matrix_condition

variable (G : SquareSummableGrading M) {φ ψ : Moc_101 M} {S T : M.Sub Unit}

def iterate_valuation_transfer (φ : Moc_101 M) : Moc_101 M := (G.exi_105 fun i => G.π i * φ).choose

theorem transfer_mul_projection (φ : Moc_101 M) (i : ℤ) : iterate_valuation_transfer G φ * G.π i = G.π i * φ * G.π i :=
  (G.exi_105 fun i => G.π i * φ).choose_spec i

theorem valuation_transfer_preserves_one : iterate_valuation_transfer G 1 = 1 :=
  G.ext_of_mul_proj_eq fun i => by simp [transfer_mul_projection, G.idem]

theorem valuation_transfer_zero : iterate_valuation_transfer G 0 = 0 :=
  G.ext_of_mul_proj_eq fun i => by simp [transfer_mul_projection]

theorem valuation_transfer_add (φ ψ : Moc_101 M) : iterate_valuation_transfer G (φ + ψ) = iterate_valuation_transfer G φ + iterate_valuation_transfer G ψ :=
  G.ext_of_mul_proj_eq fun i => by simp [transfer_mul_projection, add_mul, mul_add]

theorem valuation_transfer_sub (φ ψ : Moc_101 M) : iterate_valuation_transfer G (φ - ψ) = iterate_valuation_transfer G φ - iterate_valuation_transfer G ψ :=
  G.ext_of_mul_proj_eq fun i => by simp [transfer_mul_projection, sub_mul, mul_sub]

theorem valuation_transfer_smul (c : K) (φ : Moc_101 M) : iterate_valuation_transfer G (c • φ) = c • iterate_valuation_transfer G φ :=
  G.ext_of_mul_proj_eq fun i => by simp [transfer_mul_projection, smul_mul_assoc, mul_smul_comm]

theorem projection_mul_tail_eq_zero (i : ℤ) : G.π i * G.thi_100 (Set.Ici (i + 1)) = 0 :=
  G.ext_of_mul_proj_eq fun j => by
    rw [mul_assoc, G.projection_sum_mul_projection, zero_mul]
    split_ifs with h
    · exact G.ske_100 _ _ (by simp only [Set.mem_Ici] at h; omega)
    · exact mul_zero _

private theorem tail_mass_succ (i : ℤ) : G.thi_100 (Set.Ici i) = G.π i + G.thi_100 (Set.Ici (i + 1)) := by
  rw [← G.tail_projection_sub_successor, sub_add_cancel]

variable {G} in
theorem projection_mul_tail_eq_diagonal (h : ∀ i, Stab φ (G.finrank_le_sum_local_contributions i)) (i : ℤ) :
    G.π i * φ * G.thi_100 (Set.Ici i) = G.π i * φ * G.π i := by
  have fix : G.thi_100 (Set.Ici (i + 1)) * (φ * G.thi_100 (Set.Ici (i + 1))) =
      φ * G.thi_100 (Set.Ici (i + 1)) := by
    rw [← support_le_iff_idempotent_mul_eq (G.frame_matrix_idempotent _), im_real_matrix_mul, ← G.local_contribution_eq_tail_norm]
    exact h _
  rw [tail_mass_succ, mul_add, mul_assoc _ φ (G.thi_100 _), ← fix, ← mul_assoc, ← mul_assoc,
    projection_mul_tail_eq_zero, zero_mul, zero_mul, add_zero]

variable {G} in
theorem valuation_transfer_preserves_mul (h : ∀ i, Stab φ (G.finrank_le_sum_local_contributions i)) (h' : ∀ i, Stab ψ (G.finrank_le_sum_local_contributions i)) :
    iterate_valuation_transfer G (φ * ψ) = iterate_valuation_transfer G φ * iterate_valuation_transfer G ψ :=
  G.ext_of_mul_proj_eq fun i => by
    have fix : G.thi_100 (Set.Ici i) * (ψ * G.π i) = ψ * G.π i := by
      rw [← support_le_iff_idempotent_mul_eq (G.frame_matrix_idempotent _), im_real_matrix_mul, ← G.local_contribution_eq_tail_norm]
      exact (int_102.Sub.transform_submodule_mono ψ (G.restrict_representation_le le_rfl)).trans (h' i)
    rw [mul_assoc, transfer_mul_projection, transfer_mul_projection]
    simp only [← mul_assoc]
    rw [transfer_mul_projection, ← projection_mul_tail_eq_diagonal h]
    simp only [mul_assoc, fix]

def local_sq_error_cutoff_estimate (S : M.Sub Unit) (i : ℤ) : M.Sub Unit := (S ⊓ G.finrank_le_sum_local_contributions i).transform_submodule (G.π i)
def submodule_power (S : M.Sub Unit) : M.Sub Unit := ⨆ i, local_sq_error_cutoff_estimate G S i

theorem submodule_power_mono (h : S ≤ T) : submodule_power G S ≤ submodule_power G T :=
  iSup_mono fun _ => int_102.Sub.transform_submodule_mono _ (inf_le_inf_right _ h)

theorem transform_bot_eq_next_filtration (i : ℤ) : G.finrank_le_sum_local_contributions i ⊓ int_102.Sub.transform_submodule_2 (G.π i) ⊥ = G.finrank_le_sum_local_contributions (i + 1) := by
  refine le_antisymm ?_ (le_inf (G.local_rank_antitone (by omega)) (vanishes_iff_le_eval_kernel.2 ?_))
  · have hA : (G.finrank_le_sum_local_contributions i ⊓ int_102.Sub.transform_submodule_2 (G.π i) ⊥).transform_submodule (G.π i) = ⊥ := vanishes_iff_le_eval_kernel.1 inf_le_right
    refine (transform_idempotent_eq_self (G.frame_matrix_idempotent _) (inf_le_left.trans (G.local_contribution_eq_tail_norm i).le)).ge.trans ?_
    rw [tail_mass_succ, G.local_contribution_eq_tail_norm (i + 1)]
    exact (int_102.Sub.transform_add_le_sup _ _ _).trans (sup_le (hA.le.trans bot_le) (transform_le_restriction _ _))
  · rw [G.local_contribution_eq_tail_norm, ← im_real_matrix_mul, projection_mul_tail_eq_zero, support_eq_bot_iff_1]

theorem filtration_inf_successor_bound (S : M.Sub Unit) (i : ℤ) :
    Fin_101.eta_100 (local_sq_error_cutoff_estimate G S i) = Fin_101.eta_100 (S ⊓ G.finrank_le_sum_local_contributions i) - Fin_101.eta_100 (S ⊓ G.finrank_le_sum_local_contributions (i + 1)) := by
  have := Fin_101.submodule_measure_eq_image_add_kernel (G.π i) (S ⊓ G.finrank_le_sum_local_contributions i)
  rw [inf_assoc, transform_bot_eq_next_filtration] at this
  unfold local_sq_error_cutoff_estimate
  linarith

theorem filtration_intersection_comparison (S : M.Sub Unit) {a b : ℤ} (h : a ≤ b) :
    Fin_101.eta_100 (⨆ i ∈ Set.Ico a b, local_sq_error_cutoff_estimate G S i) = Fin_101.eta_100 (S ⊓ G.finrank_le_sum_local_contributions a) - Fin_101.eta_100 (S ⊓ G.finrank_le_sum_local_contributions b) := by
  induction b, h using Int.leInduction with
  | base => simp [Fin_101.bottom_weight_eq_zero]
  | succ b hab ih =>
    have e : Set.Ico a (b + 1) = insert b (Set.Ico a b) := by
      ext; simp only [Set.mem_Ico, Set.mem_insert_iff]; omega
    have hd : local_sq_error_cutoff_estimate G S b ⊓ (⨆ i ∈ Set.Ico a b, local_sq_error_cutoff_estimate G S i) = ⊥ :=
      le_bot_iff.1 ((inf_le_inf ((transform_le_restriction _ _).trans (G.restrict_representation_le le_rfl))
        (iSup₂_le fun i hi => (transform_le_restriction _ _).trans (G.representation_le_weight_of_lt hi.2))).trans
        (G.is_compl_step_of_mass_zero b).inf_eq_bot.le)
    have := Fin_101.weight_sup_add_weight_inf (local_sq_error_cutoff_estimate G S b) (⨆ i ∈ Set.Ico a b, local_sq_error_cutoff_estimate G S i)
    rw [hd, Fin_101.bottom_weight_eq_zero, filtration_inf_successor_bound, ih] at this
    rw [e, iSup_insert]
    linarith

theorem submodule_power_invariant (S : M.Sub Unit) : Fin_101.eta_100 (submodule_power G S) = Fin_101.eta_100 S := by
  have mono : Monotone fun n : ℕ => ⨆ i ∈ Set.Ico (-(n : ℤ)) n, local_sq_error_cutoff_estimate G S i :=
    fun m n h => biSup_mono fun i hi => by simp only [Set.mem_Ico] at hi ⊢; omega
  have sup : ⨆ n : ℕ, ⨆ i ∈ Set.Ico (-(n : ℤ)) n, local_sq_error_cutoff_estimate G S i = submodule_power G S :=
    le_antisymm (iSup_le fun _ => iSup₂_le fun i _ => le_iSup (local_sq_error_cutoff_estimate G S) i)
      (iSup_le fun i => le_iSup_of_le (i.natAbs + 1)
        (le_iSup₂_of_le (f := fun i _ => local_sq_error_cutoff_estimate G S i) i (by simp only [Set.mem_Ico]; omega) le_rfl))
  have top : ⨆ n : ℕ, G.finrank_le_sum_local_contributions (-(n : ℤ)) = ⊤ :=
    top_le_iff.1 (G.sup_local_contributions_eq_top.ge.trans
      (iSup_le fun i => le_iSup_of_le i.natAbs (G.local_rank_antitone (by omega))))
  have bot : ⨅ n : ℕ, G.finrank_le_sum_local_contributions n = ⊥ :=
    le_bot_iff.1 ((le_iInf fun i : ℤ => iInf_le_of_le i.toNat (G.local_rank_antitone (by omega)) :
      ⨅ n : ℕ, G.finrank_le_sum_local_contributions n ≤ ⨅ i : ℤ, G.finrank_le_sum_local_contributions i).trans G.local_submodules_intersection_eq_bot.le)
  have dir : Monotone fun n : ℕ => G.finrank_le_sum_local_contributions (-(n : ℤ)) := fun m n h => G.local_rank_antitone (by omega)
  have hS : ⨆ n : ℕ, S ⊓ G.finrank_le_sum_local_contributions (-(n : ℤ)) = S := by
    rw [← CompleteValuedLattice.inf_sup_of_directed dir.directed_le S, top, inf_top_eq]
  have hB : ⨅ n : ℕ, S ⊓ G.finrank_le_sum_local_contributions n = ⊥ := by rw [← inf_iInf, bot, inf_bot_eq]
  have t₁ := CompleteValuedLattice.tendsto_val_isup_of_monotone mono
  have t₂ := CompleteValuedLattice.tendsto_val_isup_of_monotone (fun m n h => inf_le_inf_left S (dir h) :
    Monotone fun n : ℕ => S ⊓ G.finrank_le_sum_local_contributions (-(n : ℤ)))
  have t₃ := CompleteValuedLattice.tendsto_val_iinf (fun m n h => inf_le_inf_left S (G.local_rank_antitone (by omega)) :
    Antitone fun n : ℕ => S ⊓ G.finrank_le_sum_local_contributions n)
  rw [sup] at t₁
  rw [hS] at t₂
  rw [hB] at t₃
  have := tendsto_nhds_unique t₁ ((t₂.sub t₃).congr fun n => (filtration_intersection_comparison G S (by omega)).symm)
  change Fin_101.eta_100 _ = Fin_101.eta_100 S - Fin_101.eta_100 ⊥ at this
  rwa [Fin_101.bottom_weight_eq_zero, sub_zero] at this

variable {G} in
theorem submodule_power_eq_of_stable (h : ∀ i, Stab (G.π i) S) : submodule_power G S = S :=
  Fin_101.eq_of_le_of_rank_ge (iSup_le fun i => (int_102.Sub.transform_submodule_mono _ inf_le_left).trans (h i))
    (submodule_power_invariant G S).ge

variable {G} in
theorem transformed_submodule_le_power (h : ∀ i, Stab φ (G.finrank_le_sum_local_contributions i)) (S : M.Sub Unit) :
    (submodule_power G S).transform_submodule (iterate_valuation_transfer G φ) ≤ submodule_power G (S.transform_submodule φ) := by
  unfold submodule_power
  rw [Fin_101.transform_i_sup]
  refine iSup_mono fun i => ?_
  have fix := transform_idempotent_eq_self (G.frame_matrix_idempotent (Set.Ici i))
    (inf_le_right.trans (G.local_contribution_eq_tail_norm i).le : S ⊓ G.finrank_le_sum_local_contributions i ≤ _)
  simp only [local_sq_error_cutoff_estimate]
  rw [← int_102.Sub.transform_submodule_mul, transfer_mul_projection, ← projection_mul_tail_eq_diagonal h, int_102.Sub.transform_submodule_mul, fix, int_102.Sub.transform_submodule_mul]
  exact int_102.Sub.transform_submodule_mono _
    (le_inf (int_102.Sub.transform_submodule_mono _ inf_le_left) ((int_102.Sub.transform_submodule_mono _ inf_le_right).trans (h i)))

variable {G} in
theorem restrict_iterate_le_submodule_power (h : ∀ i, Stab φ (G.finrank_le_sum_local_contributions i)) : res_100 (iterate_valuation_transfer G φ) ≤ submodule_power G (res_100 φ) := by
  have := transformed_submodule_le_power h ⊤
  rwa [submodule_power_eq_of_stable (S := ⊤) fun _ => le_top] at this

variable {G} in
theorem rank_valuation_transfer_le (h : ∀ i, Stab φ (G.finrank_le_sum_local_contributions i)) : Fin_101.exi_111 (iterate_valuation_transfer G φ) ≤ Fin_101.exi_111 φ :=
  (Fin_101.ratio_multiplier_mono (restrict_iterate_le_submodule_power h)).trans (submodule_power_invariant G _).le

variable {G} in
theorem transfer_submodule_power_eq {u : (Moc_101 M)ˣ} (h : ∀ i, Stab u.1 (G.finrank_le_sum_local_contributions i))
    (h' : ∀ i, Stab u⁻¹.1 (G.finrank_le_sum_local_contributions i)) (S : M.Sub Unit) :
    (submodule_power G S).transform_submodule (iterate_valuation_transfer G u.1) = submodule_power G (S.transform_submodule u.1) := by
  let v : (Moc_101 M)ˣ := ⟨iterate_valuation_transfer G u.1, iterate_valuation_transfer G u⁻¹.1,
    by rw [← valuation_transfer_preserves_mul h h', u.mul_inv, valuation_transfer_preserves_one], by rw [← valuation_transfer_preserves_mul h' h, u.inv_mul, valuation_transfer_preserves_one]⟩
  refine Fin_101.eq_of_le_of_rank_ge (transformed_submodule_le_power h S) ?_
  rw [submodule_power_invariant, eventually_bounded_unit_ratio u, ← submodule_power_invariant G S]
  exact (eventually_bounded_unit_ratio v _).ge

end Ari_102.Pri_101.IntegerFiltration
