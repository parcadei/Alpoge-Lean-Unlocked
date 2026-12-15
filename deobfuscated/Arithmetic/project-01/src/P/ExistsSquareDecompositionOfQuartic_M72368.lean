import P.DetScaledEvaluationsEqSmul_M97798
import P.ExistsBoundedCounterexampleCondition_M43479
import P.TransferDefinableIffFromDistinguishedM_M01897
import P.MatrixSubmoduleBoundCombined_M40629
import P.FgAdjoinAndIsTranscendenceBasis_M21865
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ValuedPolynomialAlgebra.ValuedPolynomialMatrices
open MvPolynomial Sum ArithmeticPolynomials_5 ArithmeticPolynomials_5.C ArithmeticPolynomials_5.C.PolynomialCoefficients_5 w_arith.V.EffectiveForm_1 w_arith.IntegralPolynomialCoordinates
open E291425 (base_field)
open ValuedFieldExtensions_6 (affineHeight_1 affine_height_smul affine_height_pow affine_height_const affine_height_nonneg_2)
open Fintype (card)
attribute [local irreducible] ArithmeticPolynomials_5.exists_ring_maps_with_nilpotent_images
noncomputable section
variable {γ ι α β σ : Type} [Fintype γ] [Fintype ι] [Fintype α] [Fintype β] [Fintype σ] {g d δ t n : ℕ} {H : ℝ}
theorem tendsto_of_flat_valuation_transfer {P : field_predicate (Option γ)} {c : γ → base_field} (l : card γ ≤ g) (bounded_bilinear_relation_complexity : expression_bound_condition g P) (H1 : 1 ≤ H) (hc : ∀ j, affineHeight_1 ![1, c j] ≤ H) {a : base_field}
    (h : P base_field fun o => o.elim a c) : ∃ b, affineHeight_1 ![1, b] ≤ (T 6 g : ℕ) * H ∧ P base_field fun o => o.elim b c := by
  by_cases al : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra base_field Ω] (a : Ω),
    P Ω (fun o => o.elim a fun j => algebraMap base_field Ω (c j)) → IsAlgebraic base_field a
  · obtain ⟨S, -, s1, s2⟩ := symplectic_similitude_product_transport γ g P c H l bounded_bilinear_relation_complexity H1 hc al
    exact ⟨a, s1 _ (s2 _ h), h⟩
  simp only [not_forall] at al
  obtain ⟨Ω, _, _, _, b, p, tr⟩ := al
  obtain ⟨μ, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ := gen bounded_bilinear_relation_complexity c tr
  obtain ⟨m, number_field_polynomial_data_2⟩ := ArithmeticProjectorData.exists_nat_aeval_ne_zero_of_degree_le (L := base_field) dot_product_singleton_words (ArithmeticProjectorData.nat_degree_gluing_le.trans m1.1)
  have u : integrality_degree_bound_2 g g + 1 ≤ T 6 g := flat_local_transfer_1 5 0 ((integrality_bound_step (Le.measure_singleton_eq_zero (j := 0) ((Nat.add_le_add_left (by omega) g).trans
    (term_le_fibre_bound 0 _)))).add Le.exists_exponential_counting_parameters)
  exact ⟨_, (affine_height_nat_le m).trans (le_trans (by exact_mod_cast (Nat.succ_le_of_lt m.2).trans u)
    (le_mul_of_one_le_right (Nat.cast_nonneg _) H1)), (ad_cube_apply_eq_ad_apply base_field _ number_field_polynomial_data_2).2 p⟩
theorem exists_specialization_over_base_field {P : field_predicate (γ ⊕ ι)} {c : γ → base_field} (l : card γ + card ι ≤ g) (bounded_bilinear_relation_complexity : expression_bound_condition g P) (H1 : 1 ≤ H) (hc : ∀ j, affineHeight_1 ![1, c j] ≤ H)
    {x : ι → base_field} (base_bound_of_witness : P base_field (Sum.elim c x)) : ∃ y, P base_field (Sum.elim c y) ∧ ∀ i, affineHeight_1 ![1, y i] ≤ (T 10 g : ℕ) * H := by
  classical
  have H0 := zero_le_one.trans H1
  have b : T 6 (g + g) ^ g ≤ T 10 g := flat_local_transfer_1 10 0 ((((Le.measure_singleton_eq_zero (j := 0) (le_iterate 0 g)).add (.measure_singleton_eq_zero (le_iterate 0 g))).T 6).pow (.measure_singleton_eq_zero (le_iterate 0 g)))
  have evr_100 : 1 ≤ T 6 (g + g) := le_trans (by norm_num) (contains_special_linear_growth 6 _)
  generalize hB : T 6 (g + g) = B at b evr_100
  have vector_submodule_of_matrix : (1 : ℝ) ≤ B := Nat.one_le_cast.2 evr_100
  have k : ∀ J : Finset ι, ∃ v u : ι → base_field, (∀ j, affineHeight_1 ![1, v j] ≤ B ^ J.card * H) ∧
      P base_field (Sum.elim c fun j => if j ∈ J then v j else u j) := fun J => by
    induction J using Finset.induction_on with
    | empty => exact ⟨fun _ => (0 : ℕ), x, fun _ => (affine_height_nat_le 0).trans (by simpa using H1), by simpa using base_bound_of_witness⟩
    | insert i J n ih =>
      obtain ⟨v, u, h, s⟩ := ih
      rw [Finset.card_insert_of_notMem n, pow_succ', mul_assoc]
      have t1 : H ≤ B ^ J.card * H := le_mul_of_one_le_left H0 (one_le_pow₀ vector_submodule_of_matrix)
      generalize (B : ℝ) ^ J.card * H = H' at h t1 ⊢
      obtain ⟨a, a1, w, a2⟩ := tendsto_of_flat_valuation_transfer (g := g + g) (c := Sum.elim c v) (a := u i) (P := fun Ω _ p => ∃ w : ι → Ω, P Ω (Sum.elim
          (fun j => p (some (inl j))) fun j => if j = i then p none else if j ∈ J then p (some (inr j)) else w j))
        (by rw [Fintype.card_sum]; omega) (transfer_definable_iff_from_distinguished_model.mono (show g + card ι ≤ g + g by omega) (transfer_definable_iff_from_distinguished_model.iff (fun Ω _ p => exists_congr fun u =>
          (congrArg (P Ω) (_root_.funext fun j => by
            rcases j with j | j
            · rfl
            · simp only [Function.comp_apply, elim_inr]; split_ifs <;> rfl)).to_iff)
          (transfer_definable_iff_from_distinguished_model.ex (transfer_definable_iff_from_distinguished_model.exists_polynomial_lift_with_support (γ' := Option (γ ⊕ ι) ⊕ ι) (Sum.elim (fun j => inl (some (inl j)))
            fun j => if j = i then inl none else if j ∈ J then inl (some (inr j)) else inr j) bounded_bilinear_relation_complexity)))) (H1.trans t1)
        (by rintro (j | j); exacts [(hc j).trans t1, h j])
        ⟨u, (congrArg (fun z => P base_field (Sum.elim c z)) (_root_.funext fun j => by by_cases z : j = i <;> simp [z, n])).mp s⟩
      refine ⟨fun j => if j = i then a else v j, w, fun j => ?_, (congrArg (fun z => P base_field (Sum.elim c z)) (_root_.funext fun j => ?_)).mp a2⟩
      · beta_reduce
        split_ifs
        exacts [hB ▸ a1, (h j).trans (le_mul_of_one_le_left (H0.trans t1) vector_submodule_of_matrix)]
      by_cases z : j = i <;> simp [z]
  obtain ⟨v, u, h, s⟩ := k Finset.univ
  refine ⟨v, by simpa using s, fun j => (h j).trans (mul_le_mul_of_nonneg_right ?_ H0)⟩
  exact_mod_cast (Nat.pow_le_pow_right evr_100 (by rw [Finset.card_univ]; omega)).trans b
theorem exists_polynomial_of_unit_derivative {v : α → base_field} (h : affineHeight_1 v ≤ H) : ∃ s : base_field, s ≠ 0 ∧ ∀ i, affineHeight_1 ![1, (s • v) i] ≤ H := by
  by_cases z : v = 0
  · exact ⟨1, one_ne_zero, fun i => le_trans (by simpa [z, ArithmeticCoordinates_1.S] using ArithmeticCoordinates_1.S.exists_bounded_local_ideal_expansion (H := H)) ((affine_height_nonneg_2 v).trans h)⟩
  obtain ⟨m, m0⟩ := Function.ne_iff.1 z
  refine ⟨(v m)⁻¹, inv_ne_zero m0, fun i => le_trans (le_of_eq (congrArg affineHeight_1 (_root_.funext fun k => ?_)))
    ((ArithmeticCoordinates_1.fg_adjoin_and_is_transcendence_basis ((v m)⁻¹ • v) ![m, i]).trans ((affine_height_smul v (inv_ne_zero m0)).trans_le h))⟩
  fin_cases k
  exacts [(inv_mul_cancel₀ m0).symm, rfl]

variable [DecidableEq ι] [DecidableEq β] (a₀ : α)
def OrthogonalMatrixSplitting {R : Type} [CommRing R] (z : σ × (α ⊕ β ⊕ β) ⊕ PeriodIsogenyData ι α β δ t → R) : ((β × β) ⊕ (ι × ι)) ⊕ σ × ((ι × α) ⊕ (ι × ι) ⊕ ι) → R :=
  Sum.elim (inverse_matrix_relations a₀ (z ∘ inr)) fun p => E a₀ (z ∘ inr) (fun a => z (inl (p.1, inl a))) (fun l => z (inl (p.1, inr (inl l))))
    (fun l => z (inl (p.1, inr (inr l)))) p.2
theorem aeval_orthogonal_splitting {R : Type} [CommRing R] (z : σ × (α ⊕ β ⊕ β) ⊕ PeriodIsogenyData ι α β δ t → R) (k) :
    aeval z (OrthogonalMatrixSplitting a₀ (X : _ → MvPolynomial _ ℤ) k) = OrthogonalMatrixSplitting a₀ z k := by
  rcases k with k | k <;> simp only [OrthogonalMatrixSplitting, elim_inl, elim_inr, map_inverse_matrix_relations, map_polynomial_expression, Function.comp_def, aeval_X]
theorem bounded_weighted_family_estimate (h : card ι ≤ n) (hd : d ≤ n) (n0 : 0 < n) : card (Fin d → ι) ≤ n ^ n := by
  rw [Fintype.card_fun, Fintype.card_fin]
  exact (Nat.pow_le_pow_left h d).trans (Nat.pow_le_pow_right n0 hd)
theorem bounded_orthogonal_matrix_splitting (h : card ι ≤ n) (ha : card α ≤ n) (hb : card β ≤ n) (hd : δ ≤ n) (ht : t ≤ n) (n0 : 0 < n) (k) :
    Bounded_1 (4 * (n ^ n + (n + 2) * (n + 2))) (OrthogonalMatrixSplitting (σ := σ) (ι := ι) (β := β) (δ := δ) (t := t) a₀ X k) := by
  have i : ∀ (p : Prop) [Decidable p] g, Bounded_1 g (if p then 1 else 0 : MvPolynomial (σ × (α ⊕ β ⊕ β) ⊕ PeriodIsogenyData ι α β δ t) ℤ) :=
    fun p _ g => by split_ifs; exacts [bounded_mono_3 g.zero_le bounded_one_1, eq_zero_of_derivation_relation]
  have u : ∀ a (q : β → σ × (α ⊕ β ⊕ β) ⊕ PeriodIsogenyData ι α β δ t) j, Bounded_1 (n + 2) (eva_110 a (X ∘ inr) (fun l => X (q l)) j) := fun a q j =>
    bounded_mono_3 (by omega) (bounded_sum_and_prod_3 fun l => bounded_mul_add_bounds (bounded_one_mv_polynomial_variable _) (bounded_one_mv_polynomial_variable _)).1
  have w : ∀ {d} (c : (Fin d → ι) → σ × (α ⊕ β ⊕ β) ⊕ PeriodIsogenyData ι α β δ t) v, d ≤ n → (∀ j, Bounded_1 (n + 2) (v j)) →
      Bounded_1 (n ^ n + (n + 2) * (n + 2)) (det_scaled_evaluations_eq_smul (fun ω => X (c ω)) v) := fun {d} c v l wed_100 =>
    bounded_mono_3 (by have := bounded_weighted_family_estimate h l n0; rw [Fintype.card_fin]; nlinarith) (bounded_sum_and_prod_3 fun ω => bounded_mul_add_bounds (bounded_one_mv_polynomial_variable _) (bounded_sum_and_prod_3 fun k => wed_100 _).2).1
  generalize n ^ n = N at w ⊢
  rcases k with (⟨l, l'⟩ | ⟨l, l'⟩) | ⟨s, ⟨l, l'⟩ | ⟨l, l'⟩ | l⟩
  · exact bounded_mono_3 (by have := Nat.mul_le_mul h ha; rw [Fintype.card_prod]; nlinarith) (bounded_sub_succ (bounded_sum_and_prod_3 fun p => bounded_mul_add_bounds (bounded_one_mv_polynomial_variable _) (bounded_one_mv_polynomial_variable _)).1 (i _ _))
  · exact bounded_mono_3 (by nlinarith) (bounded_sub_succ (bounded_sum_and_prod_3 fun p => bounded_mul_add_bounds (bounded_one_mv_polynomial_variable _) (bounded_one_mv_polynomial_variable _)).1 (i _ _))
  · exact bounded_mono_3 (by nlinarith) (bounded_sub_succ (bounded_mul_add_bounds (bounded_one_mv_polynomial_variable _) (u _ _ _)) (bounded_mul_add_bounds (bounded_one_mv_polynomial_variable _) (u _ _ _)))
  · exact bounded_mono_3 (by nlinarith) (bounded_sub_succ (bounded_mul_add_bounds (w _ _ hd (u _ _)) (u _ _ _)) (bounded_mul_add_bounds (w _ _ hd (u _ _)) (u _ _ _)))
  · exact bounded_mono_3 (by nlinarith) (bounded_sub_succ (g := 3 * (N + (n + 2) * (n + 2))) (bounded_mono_3 (by nlinarith) (bounded_pow_of_bounded (u _ _ _) _))
      (bounded_mono_3 (by nlinarith) (bounded_sum_and_prod_3 fun j => bounded_mul_add_bounds (w _ _ ht (u _ _)) (w _ _ hd (u _ _))).1))
theorem exists_quartic_decomposition : 4 * (n ^ n + (n + 2) * (n + 2)) ≤ T 9 n ∧ 4 * ((n + 2) * (n + 2) * (n ^ n + (n + 2))) ≤ T 9 n := by
  have r : ∀ j, Le j (T 0 n) (n + 2) := fun j => .measure_singleton_eq_zero ((Nat.add_le_add_left (by omega) n).trans (term_le_fibre_bound 0 _))
  have r' : Le 2 (T 0 n) (n ^ n) := (Le.measure_singleton_eq_zero (j := 0) (le_iterate 0 n)).pow (.measure_singleton_eq_zero (le_iterate 0 n))
  exact ⟨flat_local_transfer_1 4 0 ((Le.exists_exponential_counting_parameters (j := 3) (a := 4)).mul (r'.add ((r 1).mul (r 1)))),
    flat_local_transfer_1 5 0 ((Le.exists_exponential_counting_parameters (j := 4) (a := 4)).mul (((r 2).mul (r 2)).mul (r'.add (r 2))))⟩
theorem exists_square_decomposition_of_quartic (h : card ι ≤ n) (ha : card α ≤ n) (hb : card β ≤ n) (hd : δ ≤ n) (ht : t ≤ n) (hs : card σ ≤ n) (n0 : 0 < n) :
    card (σ × (α ⊕ β ⊕ β)) + card (PeriodIsogenyData ι α β δ t) ≤ T 9 n := by
  refine le_trans ?_ exists_quartic_decomposition.2
  have a := bounded_weighted_family_estimate h hd n0
  have b := bounded_weighted_family_estimate h ht n0
  simp only [Fintype.card_prod, Fintype.card_sum]
  generalize n ^ n = N at a b ⊢
  calc _ ≤ n * (n + (n + n)) + (n * (n * n) + (n * (n * n) + (n * n + (n * N + n * (n * N))))) := by gcongr
    _ ≤ _ := by ring_nf; omega
theorem orthogonal_matrix_splitting_zero_criterion (h : card ι ≤ n) (ha : card α ≤ n) (hb : card β ≤ n) (hd : δ ≤ n) (ht : t ≤ n) (n0 : 0 < n) :
    expression_bound_condition (T 9 n) fun Ω _ (z : σ × (α ⊕ β ⊕ β) ⊕ PeriodIsogenyData ι α β δ t → Ω) => ∀ k, OrthogonalMatrixSplitting a₀ z k = 0 := by
  classical
  refine transfer_definable_iff_from_distinguished_model.iff (fun Ω _ z => ?_) (defect_eq_dim_sub_of_is_least (R := Finset.univ.image (OrthogonalMatrixSplitting a₀ X)) fun r m => ?_)
  · simp only [Finset.forall_mem_image, Finset.mem_univ, forall_true_left, aeval_orthogonal_splitting]
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 m
    exact bounded_mono_3 exists_quartic_decomposition.1 (bounded_orthogonal_matrix_splitting a₀ h ha hb hd ht n0 k)
theorem inverse_system_zero_iff {R : Type} [CommRing R] (p : σ → α → R) (q q' : σ → β → R) (y : PeriodIsogenyData ι α β δ t → R) :
    (∀ k, OrthogonalMatrixSplitting a₀ (Sum.elim (fun k => Sum.elim (p k.1) (Sum.elim (q k.1) (q' k.1)) k.2) y) k = 0) ↔
      (∀ k, inverse_matrix_relations a₀ y k = 0) ∧ ∀ s k, E a₀ y (p s) (q s) (q' s) k = 0 := Sum.forall.trans (and_congr .rfl Prod.forall)
theorem analytic_bound_of_arithmetic_data (h : card ι ≤ n) (ha : card α ≤ n) (hb : card β ≤ n) (hd : δ ≤ n) (ht : t ≤ n) (hs : card σ ≤ n) (n0 : 0 < n) (H1 : 1 ≤ H)
    {p : σ → α → base_field} {q q' : σ → β → base_field} (hp : ∀ s, affineHeight_1 (p s) ≤ H) (hq : ∀ s, affineHeight_1 (q s) ≤ H) (hq' : ∀ s, affineHeight_1 (q' s) ≤ H)
    {y : PeriodIsogenyData ι α β δ t → base_field} (e0 : ∀ k, inverse_matrix_relations a₀ y k = 0) (e : ∀ s k, E a₀ y (p s) (q s) (q' s) k = 0) : ∃ y : PeriodIsogenyData ι α β δ t → base_field,
      (∀ k, inverse_matrix_relations a₀ y k = 0) ∧ (∀ s k, E a₀ y (p s) (q s) (q' s) k = 0) ∧ ∀ i, affineHeight_1 ![1, y i] ≤ (T 20 n : ℕ) * H := by
  choose a a0 a1 using fun s => exists_polynomial_of_unit_derivative (hp s)
  choose b exi_122 evr_100 using fun s => exists_polynomial_of_unit_derivative (hq s)
  choose c c0 c1 using fun s => exists_polynomial_of_unit_derivative (hq' s)
  have w := inverse_system_zero_iff (ι := ι) (δ := δ) (t := t) a₀ (fun s => a s • p s) (fun s => b s • q s) fun s => c s • q' s
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := exists_specialization_over_base_field (exists_square_decomposition_of_quartic h ha hb hd ht hs n0) (orthogonal_matrix_splitting_zero_criterion a₀ h ha hb hd ht n0) H1
    (by rintro ⟨s, i | i | i⟩; exacts [a1 s i, evr_100 s i, c1 s i]) ((w y).2 ⟨e0, fun s k => relation_zero_smul a₀ y (e s k) _ _ _⟩)
  refine ⟨z, ((w z).1 map_zeta_ratio_inv_action).1, fun s k => ?_, fun i => (determinant_product_equations_of_fintype i).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (growth_comp_le (j := 10) (k := 9) le_rfl)) (zero_le_one.trans H1))⟩
  have := relation_zero_smul a₀ z (((w z).1 map_zeta_ratio_inv_action).2 s k) (a s)⁻¹ (b s)⁻¹ (c s)⁻¹
  rwa [inv_smul_smul₀ (a0 s), inv_smul_smul₀ (exi_122 s), inv_smul_smul₀ (c0 s)] at this

theorem configuration_relation_of_permutations (u : ι → base_field) : affineHeight_1 (fun ω : Fin d → ι => ∏ k, u (ω k)) ≤ d * affineHeight_1 u := by
  induction d with
  | zero => simpa using (affine_height_const (ι := Fin 0 → ι) 1).le
  | succ d ih =>
    have := HomogeneousCoordinates.ht.mul (u ∘ fun ω : Fin (d + 1) → ι => ω 0) ((fun ω : Fin d → ι => ∏ k, u (ω k)) ∘ Fin.tail)
    have a := ArithmeticCoordinates_1.fg_adjoin_and_is_transcendence_basis u fun ω : Fin (d + 1) → ι => ω 0
    have b := ArithmeticCoordinates_1.fg_adjoin_and_is_transcendence_basis (fun ω : Fin d → ι => ∏ k, u (ω k)) (Fin.tail : (Fin (d + 1) → ι) → _)
    simp only [Fin.prod_univ_succ]
    push_cast
    exact this.trans (by linarith)
theorem con_101 {y : PeriodIsogenyData ι α β δ t → base_field} {m : ℕ} (hy : ∀ i, affineHeight_1 ![1, y i] ≤ m * H) {u v : ι → base_field}
    (h : ∀ i, u i ^ (t + δ) = ∑ j, bilinear_mem_span_of_mem_span y u i j * v j) :
    δ * affineHeight_1 u ≤ card (ι × (Fin t → ι)) + card (ι × ι × (Fin t → ι)) * (m * H) + affineHeight_1 v := by
  have a := HomogeneousCoordinates.ht.lin (fun p => y (inr (inr (inr (inr p))))) ((fun ω : Fin t → ι => ∏ k, u (ω k)) ∘ Prod.snd * v ∘ Prod.fst)
  have b := HomogeneousCoordinates.ht.mul ((fun ω : Fin t → ι => ∏ k, u (ω k)) ∘ Prod.snd) (v ∘ Prod.fst)
  have c := ArithmeticCoordinates_1.fg_adjoin_and_is_transcendence_basis (fun ω : Fin t → ι => ∏ k, u (ω k)) (Prod.snd : ι × _ → _)
  have e := ArithmeticCoordinates_1.fg_adjoin_and_is_transcendence_basis v (Prod.fst : ι × (Fin t → ι) → _)
  have f := configuration_relation_of_permutations (d := t) u
  have k := ArithmeticCoordinates_1.exi_110 (x := fun p => y (inr (inr (inr (inr p))))) fun p => hy _
  have l := affine_height_pow u (t + δ)
  simp only [h, bilinear_mem_span_of_mem_span, det_scaled_evaluations_eq_smul, Finset.sum_mul, mul_assoc] at l
  simp only [Fintype.sum_prod_type, Pi.mul_apply, Function.comp_apply, l] at a
  push_cast at a
  linarith
theorem mem_of_iterate_smul_relation {a : ℕ → ℝ} {C : ℝ} (h : ∀ n, 2 * a n ≤ C + a (n + 1)) {m : ℕ} (l : m < n) (e : a n ≤ a m) : a 0 ≤ C := by_contra fun z => by
  have : ∀ n, C < a n := fun n => by
    induction n with
    | zero => exact not_le.1 z
    | succ n ih => linarith [h n]
  exact e.not_gt (strictMono_nat_of_lt_succ (fun n => by linarith [h n, this n]) l)

end
end ValuedPolynomialAlgebra.ValuedPolynomialMatrices
