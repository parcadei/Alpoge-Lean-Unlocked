module
public import P.AdmissibleMultiIndex_M34581
public import P.MapAevalInt_M97096

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
open w_arith.V.EffectiveForm_1 w_arith.V.ValuationIntegralityCriterion w_arith.V.ValuationIntegralityCriterion.degree_radius_condition NumberFieldPolynomials_2 MvPolynomial

namespace number_field_polynomial_hypothesis_2

theorem le_iterate_succ_of_pow_bound {G : ℕ → ℕ} (hG : Num_100 G) (b k : ℕ) : G b ≤ G^[k + 1] b := by
  have hb : b ≤ G b := (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hG.1 (hb.trans ih)

theorem pow_self_le_of_lift {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) : (g + 2) ^ (g + 2) ≤ G' g :=
  (h.1.2 g).trans ((le_iterate_succ_of_pow_bound h.1 g 98).trans (h.2 g))

theorem elementary_power_bounds (g : ℕ) : g + g * g ≤ (g + 2) ^ (g + 2) ∧ 2 ^ g ≤ (g + 2) ^ (g + 2) := by
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨le_trans (by nlinarith) h2, ?_⟩
  calc 2 ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

variable {S : System} {lead : S.B → S.σ}

theorem degree_le_card_mul_bound (D : ℕ) (α : S.σ →₀ ℕ) :
    (leading_exponent_shift S lead D α).degree ≤ Fintype.card S.σ * D := by
  rw [leading_exponent_shift, map_sum]
  simp only [Finsupp.degree_single]
  calc ∑ b ∈ active_basis_indices S, (D - Finsupp.weight (system_exponent S) α b) ≤ ∑ _b ∈ active_basis_indices S, D :=
        Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
    _ = (active_basis_indices S).card * D := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Fintype.card S.σ * D := by
        refine Nat.mul_le_mul_right _ ?_
        exact (Finset.card_image_le).trans (by rw [Finset.card_univ])

theorem total_degree_homogeneous_extension_le (p : MvPolynomial S.σ ℤ) :
    (exists_homogeneous_extension S lead p).totalDegree ≤ p.totalDegree + Fintype.card S.σ * p.totalDegree := by
  rw [exists_homogeneous_extension]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  change (α + leading_exponent_shift S lead p.totalDegree α).degree ≤ _
  rw [map_add]
  exact Nat.add_le_add (le_totalDegree hα) (degree_le_card_mul_bound _ α)

theorem homogeneous_extension_coeff_abs_le_sum (p : MvPolynomial S.σ ℤ) (γ : S.σ →₀ ℕ) :
    ((exists_homogeneous_extension S lead p).coeff γ).natAbs ≤ ∑ α ∈ p.support, (p.coeff α).natAbs := by
  rw [exists_homogeneous_extension, coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [coeff_monomial]
  split_ifs <;> simp

theorem sum_nat_abs_coeff_rename {ι τ : Type} [DecidableEq τ] {f : ι → τ} (hf : Function.Injective f)
    (H : MvPolynomial ι ℤ) :
    ∑ α ∈ (rename f H).support, ((rename f H).coeff α).natAbs = ∑ α ∈ H.support, (H.coeff α).natAbs := by
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun α _ => by rw [coeff_rename_mapDomain f hf]

def atlas_endomorphism (S : System) (lead : S.B → S.σ) : S.σ → MvPolynomial (S.IndependentTriple lead) ℤ :=
  fun s => if h : lead (S.β (.inl s)) ≠ s then X ⟨s, h⟩ else 1

theorem dehomogenized_evaluation_formula (hl : S.valid_leading_assignment lead) (H : MvPolynomial (S.IndependentTriple lead) ℤ) :
    aeval (atlas_endomorphism S lead) (exists_homogeneous_extension S lead (rename Subtype.val H)) = H := by
  erw [aeval_weighted_homogenization_1 (lead := lead)]
  · rw [aeval_rename]
    conv_rhs => rw [← aeval_X_left_apply H]
    congr 2
    funext t
    simp [atlas_endomorphism, t.2]
  · intro s
    simp [atlas_endomorphism, hl s]

end number_field_polynomial_hypothesis_2

open number_field_polynomial_hypothesis_2 in
theorem number_field_polynomial_condition_holds_1 : exceptional_of_lift_independent_triples := by
  intro G G' hGG' S lead g hl hg F _ x hx ⟨H, h_ne_zero_173, h_loc_24104, h_loc_17913⟩
  have ten_101 := pow_self_le_of_lift hGG' g
  have h_loc_18716 := elementary_power_bounds g
  refine ⟨exists_homogeneous_extension S lead (rename Subtype.val H), ?_, ⟨⟨_, homogeneous_extension_multihomogeneous hl _⟩, ?_, ?_⟩, ?_⟩
  · intro h0
    apply h_ne_zero_173
    rw [← dehomogenized_evaluation_formula hl H, h0, map_zero]
  · refine (total_degree_homogeneous_extension_le _).trans ?_
    have hd : (rename Subtype.val H).totalDegree ≤ g := (totalDegree_rename_le _ _).trans h_loc_24104.1
    calc (rename Subtype.val H).totalDegree + Fintype.card S.σ * (rename Subtype.val H).totalDegree
        ≤ g + g * g := Nat.add_le_add hd (Nat.mul_le_mul hg hd)
      _ ≤ G' g := h_loc_18716.1.trans ten_101
  · intro γ
    refine (homogeneous_extension_coeff_abs_le_sum _ γ).trans ?_
    rw [sum_nat_abs_coeff_rename Subtype.val_injective]
    exact h_loc_24104.2.trans (h_loc_18716.2.trans ten_101)
  · rw [aeval_weighted_homogenization_1 (lead := lead) _ (fun s => hx.2 s), aeval_rename]
    exact h_loc_17913

end w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses
