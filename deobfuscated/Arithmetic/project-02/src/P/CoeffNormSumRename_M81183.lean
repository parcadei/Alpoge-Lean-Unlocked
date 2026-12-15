module
public import P.AdmissibleMultiIndex_M34581
public import P.MapAevalInt_M97096

public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
open MvPolynomial w_arith.V.ValuationIntegralityCriterion w_arith.V.ValuationIntegralityCriterion.degree_radius_condition

variable {S : System} {lead : S.B → S.σ}

private def leading_variable_polynomial (S : System) (lead : S.B → S.σ) (s : S.σ) : MvPolynomial S.σ ℤ :=
  if lead (S.β (.inl s)) = s then 1 else X s

private theorem homogeneous_extension_ne_zero (hl : S.valid_leading_assignment lead) {H : MvPolynomial (S.IndependentTriple lead) ℤ}
    (hH : H ≠ 0) : exists_homogeneous_extension S lead (rename Subtype.val H) ≠ 0 := by
  intro h0
  have hy : ∀ s, leading_variable_polynomial S lead (lead (S.β (.inl s))) = 1 := fun s => by
    simp [leading_variable_polynomial, hl s]
  have key := aeval_weighted_homogenization_1 (leading_variable_polynomial S lead) hy (rename Subtype.val H)
  have com_102 : (leading_variable_polynomial S lead ∘ Subtype.val : S.IndependentTriple lead → _) = X ∘ Subtype.val :=
    funext fun t => by simp [leading_variable_polynomial, t.2]
  rw [h0, map_zero, aeval_rename, com_102] at key
  refine hH (rename_injective _ Subtype.val_injective ?_)
  rw [map_zero, rename_eq_aeval]
  exact key.symm

private theorem total_degree_homogeneous_extension_le (p : MvPolynomial S.σ ℤ) :
    (exists_homogeneous_extension S lead p).totalDegree ≤ (Fintype.card S.σ + 1) * p.totalDegree := by
  refine (totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun α hα => (totalDegree_monomial_le _ _).trans ?_)
  change Finsupp.degree (α + leading_exponent_shift S lead p.totalDegree α) ≤ _
  have hα : Finsupp.degree α ≤ p.totalDegree := le_totalDegree hα
  have hcard : (active_basis_indices S).card ≤ Fintype.card S.σ := Finset.card_image_le
  rw [map_add, leading_exponent_shift, map_sum]
  simp only [Finsupp.degree_single]
  calc _ ≤ p.totalDegree + ∑ _b ∈ active_basis_indices S, p.totalDegree :=
        add_le_add hα (Finset.sum_le_sum fun _ _ => Nat.sub_le _ _)
    _ ≤ _ := by
      rw [Finset.sum_const, smul_eq_mul]
      nlinarith

private theorem homogeneous_extension_coeff_abs_le_sum (p : MvPolynomial S.σ ℤ) (γ : S.σ →₀ ℕ) :
    ((exists_homogeneous_extension S lead p).coeff γ).natAbs ≤ ∑ α ∈ p.support, (p.coeff α).natAbs := by
  rw [exists_homogeneous_extension, coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [coeff_monomial]
  split_ifs <;> simp

private theorem coeff_norm_sum_rename {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (p : MvPolynomial σ ℤ) : ∑ α ∈ (rename f p).support, ((rename f p).coeff α).natAbs =
      ∑ α ∈ p.support, (p.coeff α).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun α _ => by rw [coeff_rename_mapDomain f hf]

private theorem pow_self_le_of_lift {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    (g + 2) ^ (g + 2) ≤ G' g := by
  have local_valuation_transfer_of_variable_family : id ≤ G := fun b =>
    (Nat.le_self_pow (by omega) b).trans ((Nat.pow_le_pow_left (by omega) _).trans (hG.1.2 b))
  calc (g + 2) ^ (g + 2) ≤ G g := hG.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 98 (G g)
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hG.2 g

theorem number_field_polynomial_condition_holds_1 : exceptional_of_lift_independent_triples := by
  intro G G' hG S lead g hl hσ F _ x hx ⟨H, h_ne_zero_173, h_loc_24104, h_loc_17913⟩
  have ten_101 := pow_self_le_of_lift hG g
  refine ⟨exists_homogeneous_extension S lead (rename Subtype.val H), homogeneous_extension_ne_zero hl h_ne_zero_173,
    ⟨⟨_, homogeneous_extension_multihomogeneous hl _⟩, ?_, fun γ => ?_⟩, ?_⟩
  · calc _ ≤ (Fintype.card S.σ + 1) * (rename Subtype.val H).totalDegree :=
          total_degree_homogeneous_extension_le _
      _ ≤ (g + 2) * (g + 2) :=
        Nat.mul_le_mul (by omega) (((totalDegree_rename_le _ _).trans h_loc_24104.1).trans (by omega))
      _ = (g + 2) ^ 2 := (sq _).symm
      _ ≤ _ := (Nat.pow_le_pow_right (by omega) (by omega)).trans ten_101
  · refine (homogeneous_extension_coeff_abs_le_sum _ γ).trans ?_
    rw [coeff_norm_sum_rename Subtype.val_injective]
    calc _ ≤ 2 ^ g := h_loc_24104.2
      _ ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := (Nat.pow_le_pow_right (by omega) (by omega)).trans ten_101
  · rw [aeval_weighted_homogenization_1 _ (fun s => hx.2 s), aeval_rename]
    exact h_loc_17913

end w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
