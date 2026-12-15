module
public import P.EffectiveFormBoundMono_M59263

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33.Order
open MvPolynomial w_arith.V.EffectiveForm_1

section Ring
variable {K ι : Type} [Field K] [CharZero K] {y : ι → K}

theorem aeval_mem_rat_adjoin (a : MvPolynomial ι ℚ) : aeval y a ∈ rat_adjoin_range y := by
  rw [rat_adjoin_range, Algebra.adjoin_range_eq_range_aeval]; exact ⟨a, rfl⟩

theorem exists_substitution_difference {r : K} (hr : r ∈ rat_adjoin_range y) : ∃ a : MvPolynomial ι ℚ, aeval y a = r := by
  rw [rat_adjoin_range, Algebra.adjoin_range_eq_range_aeval] at hr; exact hr

theorem aeval_mem_rat_adjoin_range (a : MvPolynomial ι ℤ) : aeval y a ∈ rat_adjoin_range y := by
  have h := aeval_map_algebraMap (R := ℤ) (A := ℚ) y a
  rw [← h]; exact aeval_mem_rat_adjoin _

theorem mem_generated_of_mem_rat_adjoin {r : K} (hr : r ∈ rat_adjoin_range y) : r ∈ gen y :=
  IntermediateField.algebra_adjoin_le_adjoin ℚ _ hr

variable {g : ℕ} {z : Fin g → K} {O : Subring K}

theorem rat_adjoin_mem_valuation_ring (hO : (O : Set K) = Submodule.span (rat_adjoin_range y) (Set.range z)) {r : K}
    (hr : r ∈ rat_adjoin_range y) : r ∈ O := by
  have h1 : (1 : K) ∈ Submodule.span (rat_adjoin_range y) (Set.range z) := by
    rw [← SetLike.mem_coe, ← hO]; exact O.one_mem
  have h2 := Submodule.smul_mem _ (⟨r, hr⟩ : rat_adjoin_range y) h1
  rw [← SetLike.mem_coe, hO]
  simpa [Subalgebra.smul_def] using h2

theorem mem_iff_exists_rat_adjoin_sum (hO : (O : Set K) = Submodule.span (rat_adjoin_range y) (Set.range z)) {x : K} :
    x ∈ O ↔ ∃ a : Fin g → K, (∀ k, a k ∈ rat_adjoin_range y) ∧ x = ∑ k, a k * z k := by
  rw [← SetLike.mem_coe, hO, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun k => c k, fun k => (c k).2, by rw [← hc]; simp [Subalgebra.smul_def]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun k => ⟨a k, ha k⟩, by simp [Subalgebra.smul_def]⟩

end Ring

section Trace
variable (E : FinitelyIndexedField) (θ : E.K)

open Classical in
def adjoin_transform (x : E.K) : E.K :=
  if h : x ∈ IntermediateField.adjoin (gen E.y) {θ} then
    ((Algebra.trace (gen E.y) (IntermediateField.adjoin (gen E.y) {θ}) ⟨x, h⟩ : gen E.y) : E.K)
  else 0

theorem trace_adjoin_eq (v : IntermediateField.adjoin (gen E.y) {θ}) :
    adjoin_transform E θ v = ((Algebra.trace (gen E.y) (IntermediateField.adjoin (gen E.y) {θ}) v : gen E.y) : E.K) := by
  simp [adjoin_transform, v.2]

theorem map_weighted_sum {g : ℕ} (a w : Fin g → E.K) (ha : ∀ k, a k ∈ gen E.y)
    (hw : ∀ k, w k ∈ IntermediateField.adjoin (gen E.y) {θ}) :
    adjoin_transform E θ (∑ k, a k * w k) = ∑ k, a k * adjoin_transform E θ (w k) := by
  have hmem : ∑ k, a k * w k = ((∑ k, (⟨a k, ha k⟩ : gen E.y) •
      (⟨w k, hw k⟩ : IntermediateField.adjoin (gen E.y) {θ}) : IntermediateField.adjoin (gen E.y) {θ}) : E.K) := by
    push_cast; rfl
  rw [hmem, trace_adjoin_eq, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul]
  push_cast
  exact congrArg _ (trace_adjoin_eq E θ ⟨w k, hw k⟩).symm

end Trace


section h_arg_13289
variable (E : FinitelyIndexedField) {G : ℕ → ℕ}

theorem power_basis_trace_formula {θ : E.K} (hθ : IsIntegral (gen E.y) θ) (v : IntermediateField.adjoin (gen E.y) {θ}) :
    adjoin_transform E θ v = ∑ j, (((IntermediateField.adjoin.powerBasis hθ).basis.repr
      (v * (IntermediateField.adjoin.powerBasis hθ).basis j) j : gen E.y) : E.K) := by
  classical
  rw [trace_adjoin_eq, Algebra.trace_eq_matrix_trace (IntermediateField.adjoin.powerBasis hθ).basis, Matrix.trace]
  push_cast
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul]

theorem coe_power_basis_apply {θ : E.K} (hθ : IsIntegral (gen E.y) θ) (i : Fin (IntermediateField.adjoin.powerBasis hθ).dim) :
    (((IntermediateField.adjoin.powerBasis hθ).basis i : IntermediateField.adjoin (gen E.y) {θ}) : E.K) =
      θ ^ (i : ℕ) := by
  rw [(IntermediateField.adjoin.powerBasis hθ).basis_eq_pow]
  push_cast
  rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.AdjoinSimple.coe_gen]

theorem integral_relation_of_scaled_root {θ : E.K} (hθ : IsIntegral (gen E.y) θ) (v : IntermediateField.adjoin (gen E.y) {θ}) :
    (v : E.K) ∈ Submodule.span (gen E.y)
      (Set.range fun i : Fin (IntermediateField.adjoin.powerBasis hθ).dim => θ ^ (i : ℕ)) := by
  rw [← (IntermediateField.adjoin.powerBasis hθ).basis.sum_repr v]
  push_cast
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [coe_power_basis_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem power_basis_expansion_comparison {θ : E.K} (hθ : IsIntegral (gen E.y) θ) (v : IntermediateField.adjoin (gen E.y) {θ})
    (a : Fin (IntermediateField.adjoin.powerBasis hθ).dim → E.K) (ha : ∀ i, a i ∈ gen E.y)
    (wed_100 : (v : E.K) = ∑ i, a i * θ ^ (i : ℕ)) (j : Fin (IntermediateField.adjoin.powerBasis hθ).dim) :
    (((IntermediateField.adjoin.powerBasis hθ).basis.repr v j : gen E.y) : E.K) = a j := by
  have hv' : v = (IntermediateField.adjoin.powerBasis hθ).basis.equivFun.symm fun i => ⟨a i, ha i⟩ := by
    apply Subtype.ext
    rw [Module.Basis.equivFun_symm_apply, wed_100]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coe_power_basis_apply, Algebra.smul_def]
    rfl
  rw [← Module.Basis.equivFun_apply, hv', LinearEquiv.apply_symm_apply]

theorem adjoin_bound_of_prime_power_window (hG : Num_100 G) (hS : CommonModulusApproximation_1 G) {θ : E.K} (hθ : IsIntegral (gen E.y) θ) {s : ℕ}
    (hs1 : 1 ≤ s) (hτ : Fintype.card E.τ ≤ s) (hθs : Alg_102 s E.y θ)
    (exists_weighted_homogeneous_monic_relation : (minpoly (gen E.y) θ).natDegree ≤ s) {x : E.K} (hx : x ∈ IntermediateField.adjoin (gen E.y) {θ})
    (hxs : Alg_102 s E.y x) : Alg_102 (G^[5] s) E.y (adjoin_transform E θ x) := by
  classical
  obtain ⟨⟨h_mem_1466, hR, -, -, -, hSp, -⟩, -⟩ := hS
  have hn : (IntermediateField.adjoin.powerBasis hθ).dim ≤ s := by
    rw [IntermediateField.adjoin.powerBasis_dim]; exact exists_weighted_homogeneous_monic_relation
  have hsG : ∀ i j, i ≤ j → G^[i] s ≤ G^[j] s := fun i j hij => hG.iterate_le_size_add_mul hij le_rfl
  have ten_101 : ∀ j : ℕ, j ≤ s → Alg_102 (G s) E.y (θ ^ j) := fun j hj => by
    have h := alg_of_size_normalized_eval hR E (w := fun _ : Unit => θ) (fun _ => hθs)
      (effective_form_bound_mono (bounded_var_pow () j) hj)
    simpa using h
  have h_loc_24887 : ∀ i, Alg_102 (G s) E.y (E.y i) := (h_mem_1466 E s θ θ hθs hθs).2.2.2.2.1
  have continuous_matrix_eq : s ≤ G s := (hG.weight_lt_of_boundary_bound s).le
  have h_loc_16179 : ∀ j : Fin (IntermediateField.adjoin.powerBasis hθ).dim, ∃ a : Fin (IntermediateField.adjoin.powerBasis hθ).dim → E.K, (∀ i, a i ∈ gen E.y ∧ Alg_102 (G^[3] s) E.y (a i)) ∧
      x * θ ^ (j : ℕ) = ∑ i, a i * θ ^ (i : ℕ) := fun j => by
    have hxj : Alg_102 (G^[2] s) E.y (x * θ ^ (j : ℕ)) :=
      (h_mem_1466 E (G s) x _ (alg_111 hxs continuous_matrix_eq) (ten_101 j (j.2.le.trans hn))).2.1
    have hfy : E.Inv_100 (G^[2] s) E.y := ⟨hτ.trans (hsG 0 2 (by norm_num)), hτ.trans (hsG 0 2 (by norm_num)),
      fun i => alg_111 (h_loc_24887 i) (hsG 1 2 (by norm_num))⟩
    have hfp : E.Inv_100 (G^[2] s) (fun i : Fin (IntermediateField.adjoin.powerBasis hθ).dim => θ ^ (i : ℕ)) :=
      ⟨hτ.trans (hsG 0 2 (by norm_num)), by simpa using hn.trans (hsG 0 2 (by norm_num)),
        fun i => alg_111 (ten_101 i (i.2.le.trans hn)) (hsG 1 2 (by norm_num))⟩
    have hmem : x * θ ^ (j : ℕ) ∈ Submodule.span (gen E.y) (Set.range fun i : Fin (IntermediateField.adjoin.powerBasis hθ).dim => θ ^ (i : ℕ)) := by
      have := integral_relation_of_scaled_root E hθ (⟨x, hx⟩ * (IntermediateField.adjoin.powerBasis hθ).basis j)
      rwa [MulMemClass.coe_mul, coe_power_basis_apply] at this
    obtain ⟨a, ha, hxa⟩ := hSp E (G^[2] s) E.τ (Fin (IntermediateField.adjoin.powerBasis hθ).dim) E.y _ _ hfy hfp hxj hmem
    exact ⟨a, fun i => ⟨(ha i).1, by simpa [Function.iterate_succ_apply'] using (ha i).2⟩, hxa⟩
  choose a ha hxa using h_loc_16179
  have trace_bound_of_entry_bounds : adjoin_transform E θ x = ∑ j, a j j := by
    have h := power_basis_trace_formula E hθ ⟨x, hx⟩
    simp only at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine power_basis_expansion_comparison E hθ _ (a j) (fun i => (ha j i).1) ?_ j
    push_cast
    rw [coe_power_basis_apply]
    exact hxa j
  rw [trace_bound_of_entry_bounds]
  have h := algebraic_size_sum hR E (fun j : Fin (IntermediateField.adjoin.powerBasis hθ).dim => (ha j j).2) (hs1.trans (hG.le_iterate_of_growth 3 s))
  refine alg_111 h ?_
  rw [show G^[5] s = G (G^[4] s) from Function.iterate_succ_apply' G 4 s]
  refine hG.1 ?_
  rw [Fintype.card_fin]
  exact hG.lev_100 le_rfl (hn.trans (hG.le_iterate_of_growth 3 s))

end h_arg_13289

end w_arith.number_field_absolute_value_condition_33.Order
