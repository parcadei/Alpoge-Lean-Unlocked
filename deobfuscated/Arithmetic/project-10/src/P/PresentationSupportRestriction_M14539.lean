module
public import P.CompareCompatibleMatrixImages_M43053

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.Core w_arith.exists_symplectic_action_with_shift.cartier_image_condition

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {ι : Type}

theorem mem_weight_filtration_mono_1 {γ γ' : ℝ} (h : γ ≤ γ') :
    weight_filtration_1 p (fun _ : ι => n) K 1 γ ≤ weight_filtration_1 p (fun _ : ι => n) K 1 γ' :=
  fun _ hQ => mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

private theorem weight_mul_le (γ γ' : ℝ) :
    weight_filtration_1 p (fun _ : ι => n) K 1 γ * weight_filtration_1 p (fun _ : ι => n) K 1 γ' ≤ weight_filtration_1 p (fun _ : ι => n) K 1 (γ + γ') :=
  Submodule.mul_le.2 fun _ hx _ hy => mul_mem_weight_filtration_add_2 hx hy

theorem wronskian_bound_mono_weight {κ : Type} {t t' : ℝ} (h : t ≤ t') (k : ℕ) (r : WittCoordinateLift p κ (AnalyticCoordinateData K n ι)) :
    wronskian_bounds_of_group_data p K n t' k r ≤ wronskian_bounds_of_group_data p K n t k r :=
  Submodule.map_mono (inf_le_inf_right _ fun _ hQ => mem_filtration_iff_support.2 fun a ha => h.trans (mem_filtration_iff_support.1 hQ a ha))

theorem pow_coeff_zero {S : Type} [CommRing S] (x : WittVector p S) (e : ℕ) : (x ^ e).coeff 0 = x.coeff 0 ^ e := by
  induction e with
  | zero => rw [pow_zero, pow_zero, WittVector.one_coeff_zero]
  | succ e ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

theorem witt_eval_rename_1 {σ τ S : Type} [CommRing S] [Algebra K S] (f : σ → τ) (x : τ → WittVector p S)
    (P : MvPolynomial σ (WittVector p K)) : witt_vector_mv_polynomial_eval p K x (rename f P) = witt_vector_mv_polynomial_eval p K (x ∘ f) P := by
  simp only [witt_vector_mv_polynomial_eval, coe_eval₂Hom, eval₂_rename]

theorem witt_eval_var {σ S : Type} [CommRing S] [Algebra K S] (x : σ → WittVector p S) (l : σ) :
    witt_vector_mv_polynomial_eval p K x (X l) = x l := by
  simp only [witt_vector_mv_polynomial_eval, coe_eval₂Hom, eval₂_X]
end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {α β : Type}

def transform_nested_polynomial_1 (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (l : β) :
    MvPolynomial (α ⊕ β) (WittVector p K) :=
  rename Sum.inl den * X (Sum.inr l) - rename Sum.inl (num l)

theorem relation_eq_witt_eval (n : ℕ) (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) :
    rel p K n den num = fun l => witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p _ K) (transform_nested_polynomial_1 den num l) := by
  funext l
  simp only [transform_nested_polynomial_1, map_sub, map_mul, witt_eval_rename_1, witt_eval_var]
  rfl

theorem total_degree_nested_transform_le {c : ℕ} {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) (l : β) :
    (transform_nested_polynomial_1 den num l).totalDegree ≤ c + 1 := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    exact Nat.add_le_add_right ((totalDegree_rename_le _ _).trans hden) 1
  · exact (totalDegree_rename_le _ _).trans ((hnum l).trans (Nat.le_succ c))
end

theorem presentation_support_restriction : w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.polynomial_interpolation_condition := by
  intro hT p _ K _ _ n α β _ _ den num c e θ b A C Y I hn hden hnum hC hH hI
  classical
  obtain ⟨-, h_loc_10516, h_loc_12207, -, -⟩ := hT p K n
  set M := Submodule.span K {x | ∃ I', finrank_adjoin_le_card_of_galois_labels p 1 I' ≤ θ ∧ x = D p K I' Y} ⊔
    associated_submodule_2 p K n b (rel p K n den num)
  have h_loc_13536 : wronskian_bounds_of_group_data p K n 1 b (rel p K n den num) = associated_submodule_2 p K n b (rel p K n den num) := rfl
  have key : ∀ J : Mat_100 fun _ : α ⊕ β => n, finrank_adjoin_le_card_of_galois_labels p 1 J ≤ θ →
      D p K J (sum_coordinate_data p K n den ^ e * A) ∈ M * weight_filtration_1 p _ K 1 ((c + 2) * b : ℕ) := by
    intro J blo_104
    have h1 : D p K J (sum_coordinate_data p K n den ^ e * A - C * Y) ∈ M * weight_filtration_1 p _ K 1 ((c + 2) * b : ℕ) := by
      rw [relation_eq_witt_eval] at hH
      have := h_loc_10516 (transform_nested_polynomial_1 den num) (c + 1) b ((θ + 1 : ℕ) : ℝ) (b : ℝ) J _
        (total_degree_nested_transform_le hden hnum) hH
      rw [← relation_eq_witt_eval] at this
      refine mul_le_mul' ?_ (mem_weight_filtration_mono_1 ?_) this
      · refine (wronskian_bound_mono_weight ?_ b _).trans (h_loc_13536.le.trans le_sup_right)
        push_cast
        linarith
      · push_cast
        linarith
    have h2 : D p K J (C * Y) ∈ M * weight_filtration_1 p _ K 1 ((c + 2) * b : ℕ) := by
      rw [derivative_mul_antidiagonal]
      refine Submodule.sum_mem _ fun q hq => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have exists_weighted_homogeneous_monic_relation := support_partial_degree_add (p := p) (1 : α ⊕ β → ℝ) q.1 q.2
      rw [hq] at exists_weighted_homogeneous_monic_relation
      have h0 := degree_nonneg_of_effective (p := p) (ω := (1 : α ⊕ β → ℝ)) (fun _ => zero_le_one) q.1
      have h_loc_23187 := degree_nonneg_of_effective (p := p) (ω := (1 : α ⊕ β → ℝ)) (fun _ => zero_le_one) q.2
      rw [mul_comm (D p K q.1 C)]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.subset_span
        (show D p K q.2 Y ∈ {x | ∃ I', finrank_adjoin_le_card_of_galois_labels p 1 I' ≤ θ ∧ x = D p K I' Y} from ⟨q.2, ?_, rfl⟩)))
        (mem_weight_filtration_mono_1 ?_ (derivative_mem_weight_filtration_2 q.1 hC))
      · linarith
      · have : (0 : ℝ) ≤ (c : ℝ) * b := by positivity
        push_cast
        nlinarith
    have := add_mem h1 h2
    rwa [map_sub, sub_add_cancel] at this
  have h_le_8386 : (rename Sum.inl (den ^ e) : MvPolynomial (α ⊕ β) (WittVector p K)).totalDegree ≤ c * e :=
    (totalDegree_rename_le _ _).trans ((totalDegree_pow _ _).trans (by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right e hden))
  have h_loc_24106 : (witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K)
      (rename Sum.inl (den ^ e) : MvPolynomial (α ⊕ β) (WittVector p K))).coeff 0 ^ p ^ (n - 1) =
      sum_coordinate_data p K n (β := β) den ^ e := by
    rw [witt_eval_rename_1, map_pow, pow_coeff_zero, sum_coordinate_data, ← pow_mul, ← pow_mul, Nat.mul_comm]
    rfl
  have hB := (h_loc_12207 (rename Sum.inl (den ^ e)) (c * e) (θ + 1) A I hn h_le_8386 (by push_cast; linarith)).1
  rw [h_loc_24106, ← pow_mul] at hB
  have hlo_136 : Submodule.span K {x | ∃ I', finrank_adjoin_le_card_of_galois_labels p 1 I' ≤ finrank_adjoin_le_card_of_galois_labels p 1 I ∧ x = D p K I' (sum_coordinate_data p K n den ^ e * A)} ≤
      M * weight_filtration_1 p _ K 1 ((c + 2) * b : ℕ) :=
    Submodule.span_le.2 fun _ ⟨I', hI', hx⟩ => hx ▸ key I' (hI'.trans hI)
  refine ((mul_le_mul' hlo_136 le_rfl).trans ?_) hB
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ((weight_mul_le _ _).trans (mem_weight_filtration_mono_1 (le_of_eq ?_)))
  push_cast
  ring

end w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound
