import P.DisjointAverageNormDistBounds_M20993

set_option autoImplicit false

noncomputable section

open Filter Topology Asymptotics Metric UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector

namespace ProjectiveVarieties_1.centralizes_rational_vector

open ComplexOperatorData

namespace analytic_slice_decomposition

variable {S S₀ S₁ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀]
  [InnerProductSpace ℂ S₀] [NormedAddCommGroup S₁] [InnerProductSpace ℂ S₁]

theorem completion_comp_apply (f : S₀ →L[ℂ] S₁) (g : S →L[ℂ] S₀) (u : Completion S) :
    (f ∘L g).completion u = f.completion (g.completion u) := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (f ∘L g).completion.continuous (f.completion.continuous.comp g.completion.continuous)
  | ih a => simp

theorem completion_mul_apply (f g : S →L[ℂ] S) (u : Completion S) : (f * g).completion u = f.completion (g.completion u) :=
  completion_comp_apply f g u

theorem exists_form_preserving_matrix (f : S₀ →L[ℂ] S) (g : S →L[ℂ] S₀) (h : ∀ u, f (g u) = u) (u : Completion S) :
    f.completion (g.completion u) = u := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (f.completion.continuous.comp g.completion.continuous) continuous_id
  | ih a => simp [h]

theorem completion_compare_local_sections_1 (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) (y : S →L[ℂ] S) (u : Completion S₀) :
    (compare_local_sections e e' y).completion u = e.completion (y.completion (e'.completion u)) := by
  unfold compare_local_sections
  rw [completion_comp_apply, completion_comp_apply]

theorem adjoint_intertwining_relation (x x' : S →L[ℂ] S) (h : SplitLieQuotient (zpow_mul_mem_padic_int_iff x) (zpow_mul_mem_padic_int_iff x')) (u v : Completion S) :
    ⟪x.completion u, v⟫_ℂ = ⟪u, x'.completion v⟫_ℂ := by
  induction u, v using Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq (Continuous.inner (𝕜 := ℂ) (x.completion.continuous.comp continuous_fst) continuous_snd)
      (Continuous.inner (𝕜 := ℂ) continuous_fst (x'.completion.continuous.comp continuous_snd))
  | ih a b => simpa using h a b

variable {P : ComplexOperatorData S} {P₀ : ComplexOperatorData S₀} {e : S →L[ℂ] S₀} {e' : S₀ →L[ℂ] S}

theorem completion_inner_sigma (hI : P.ContinuousOperatorIsomorphism P₀ e e') (u v : Completion S) :
    ⟪e.completion u, P₀.σ.completion (e.completion v)⟫_ℂ = ⟪u, P.σ.completion v⟫_ℂ := by
  induction u, v using Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq (Continuous.inner (𝕜 := ℂ) (e.completion.continuous.comp continuous_fst)
        (P₀.σ.completion.continuous.comp (e.completion.continuous.comp continuous_snd)))
      (Continuous.inner (𝕜 := ℂ) continuous_fst (P.σ.completion.continuous.comp continuous_snd))
  | ih a b => simpa [ComplexOperatorData.Q] using hI.Q a b

theorem ordered_family_iso_symm (hI : P.ContinuousOperatorIsomorphism P₀ e e') : P₀.ContinuousOperatorIsomorphism P e' e where
  n_eq := hI.n_eq.symm
  left := hI.right
  right := hI.left
  d u := by
    have := congrArg e' (hI.d (e' u))
    rw [hI.left, hI.right] at this
    exact this.symm
  h u := by
    have := congrArg e' (hI.h (e' u))
    rw [hI.left, hI.right] at this
    exact this.symm
  Q u v := by rw [← hI.Q, hI.right, hI.right]

theorem two_point_test_completion_1 {X : Module.End ℂ S} {X₀ : Module.End ℂ S₀} (f g : S →L[ℂ] S₀) (h : ∀ s, f (X s) = X₀ (g s))
    {u a : Completion S} (hl : TwoPointTestFunction X u a) : TwoPointTestFunction X₀ (g.completion u) (f.completion a) := by
  obtain ⟨s, h1, h2⟩ := hl
  refine ⟨fun j => g (s j), ?_, ?_⟩
  · refine ((g.completion.continuous.tendsto u).comp h1).congr fun j => ?_
    simp
  · refine ((f.completion.continuous.tendsto a).comp h2).congr fun j => ?_
    simp [h]

theorem two_point_test_neg {X : Module.End ℂ S} {u a : Completion S} (hl : TwoPointTestFunction X u a) : TwoPointTestFunction X (-u) (-a) := by
  obtain ⟨s, h1, h2⟩ := hl
  refine ⟨fun j => -s j, h1.neg.congr fun j => ?_, h2.neg.congr fun j => ?_⟩
  · rw [Completion.coe_neg]
  · rw [map_neg, Completion.coe_neg]

theorem inner_completion_eq_zero {X : Module.End ℂ S} {u a w : Completion S} (hl : TwoPointTestFunction X u a) (hw : tensor_subspace_condition X w) : ⟪a, w⟫_ℂ = 0 := by
  obtain ⟨s, -, h2⟩ := hl
  have h3 : Tendsto (fun j => ⟪((X (s j) : S) : Completion S), w⟫_ℂ) atTop (𝓝 ⟪a, w⟫_ℂ) :=
    h2.inner tendsto_const_nhds
  have h4 : (fun j => ⟪((X (s j) : S) : Completion S), w⟫_ℂ) = fun _ => 0 := funext fun j => hw (s j)
  rw [h4] at h3
  exact tendsto_nhds_unique h3 tendsto_const_nhds

theorem two_point_test_of_completion (hd : P.d = P.exists_real_invertible_intertwiner + P.disjoint_average_norm_dist_bounds) {u : Completion S} (h : P.completion_point_condition u) : TwoPointTestFunction P.d u 0 := by
  obtain ⟨s, h1, h2⟩ := h
  refine ⟨s, h1, ?_⟩
  have h3 := (h2 P.exists_real_invertible_intertwiner (by simp)).add (h2 P.disjoint_average_norm_dist_bounds (by simp))
  have h4 := ((Completion.continuous_coe S).tendsto _).comp h3
  rw [add_zero, Completion.coe_zero] at h4
  refine h4.congr fun j => ?_
  rw [hd]
  rfl

theorem inner_adjoint_completion (hσ : SplitLieQuotient (zpow_mul_mem_padic_int_iff P.σ) (zpow_mul_mem_padic_int_iff P.σ)) (s : S) (u : Completion S) :
    ⟪((P.d' s : S) : Completion S), u⟫_ℂ = -⟪((P.d (P.σ s) : S) : Completion S), P.σ.completion u⟫_ℂ := by
  have : P.d' s = -(P.σ (P.d (P.σ s))) := by simp [ComplexOperatorData.d']
  rw [this, Completion.coe_neg, inner_neg_left, ← adjoint_intertwining_relation _ _ hσ, ContinuousLinearMap.completion_apply_coe]

def auxiliary_polynomial_substitution_1 {r : ℕ} (b : Fin r → Completion S) (β : Fin r → ℂ) : Completion S := ∑ i, β i • b i

variable {r r₀ r₁ : ℕ}

theorem co_sub (b : Fin r → Completion S) (u v : Completion S) : co b (u - v) = co b u - co b v := by
  funext i
  simp [co, inner_sub_right]

theorem coordinates_completion_eq_matrix_mul_vec (b₀ : Fin r₀ → Completion S₀) (b : Fin r → Completion S) (f : S →L[ℂ] S₀) (β : Fin r → ℂ) :
    co b₀ (f.completion (auxiliary_polynomial_substitution_1 b β)) = operator_matrix_linear_map b₀ b f *ᵥ β := by
  funext i
  show ⟪b₀ i, f.completion (∑ l, β l • b l)⟫_ℂ = ∑ l, ⟪b₀ i, f.completion (b l)⟫_ℂ * β l
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, inner_smul_right, mul_comm]

theorem inner_linear_combination (b : Fin r → Completion S) (β : Fin r → ℂ) (w : Completion S) :
    ⟪auxiliary_polynomial_substitution_1 b β, w⟫_ℂ = ∑ l, star (β l) * co b w l := by
  unfold auxiliary_polynomial_substitution_1
  rw [sum_inner]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_smul_left]
  rfl

theorem lifting_weight_le_relative_weight (b : Fin r → Completion S) (x : S →L[ℂ] S) (A B : Matrix (Fin r) (Fin r₀) ℂ) (i j : Fin r₀) :
    (Aᴴ * completion_tuple b x * B) i j = ⟪auxiliary_polynomial_substitution_1 b fun l => A l i, x.completion (auxiliary_polynomial_substitution_1 b fun l => B l j)⟫_ℂ := by
  rw [inner_linear_combination, coordinates_completion_eq_matrix_mul_vec, Matrix.mul_assoc, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ => rfl

structure Num_100 (P : ComplexOperatorData S) (b : Fin r → Completion S) : Prop where
  uniform_bound_self_adjoint_integral_matrix : SplitLieQuotient (zpow_mul_mem_padic_int_iff P.σ) (zpow_mul_mem_padic_int_iff P.σ)
  sq : P.σ * P.σ = 1
  fr : P.IntegralDifferentialBasis b
  solve : ∀ a ∈ P.completion_submoduleᗮ, tensor_subspace_condition P.d' a → ∃ u, TwoPointTestFunction P.d u a
  eq_zero_of_recursive_divisibility : ∀ u, co b u = 0 → u ∈ P.completion_submoduleᗮ

variable {b : Fin r → Completion S} {b₀ : Fin r₀ → Completion S₀}

theorem lie_word_functional_of_index_bounds (hK : continuous_matrix_condition_1) (hSo : matrix_continuity_condition_4) (hM : matrix_continuity_condition_1) (hP : P.commuting_lefschetz_and_bounded_operators) (hb : P.IntegralDifferentialBasis b) : Num_100 P b := by
  obtain ⟨-, -, -, h4, h5, -⟩ := hK S P hP.1
  obtain ⟨-, -, -, -, -, -, -, h_loc_9582, -⟩ := hM S P hP r b hb
  refine ⟨h4, h5, hb, fun a ha hp => ?_, fun u hu => (h_loc_9582 u).2.2.1 hu⟩
  obtain ⟨u, -, hu⟩ := hSo S P hP a ha (P.d, P.d') (by simp) hp
  exact ⟨u, hu⟩

theorem Num_100.tensor_condition_completion_iff (G : Num_100 P b) (u : Completion S) : tensor_subspace_condition P.d' u ↔ tensor_subspace_condition P.d (P.σ.completion u) := by
  constructor
  · intro h s
    have h1 := h (P.σ s)
    have h2 : P.σ (P.σ s) = s := congrArg (fun f : S →L[ℂ] S => f s) G.sq
    rw [inner_adjoint_completion G.uniform_bound_self_adjoint_integral_matrix, h2, neg_eq_zero] at h1
    exact h1
  · intro h s
    rw [inner_adjoint_completion G.uniform_bound_self_adjoint_integral_matrix, h (P.σ s), neg_zero]

theorem Num_100.window_mem_completion_submodule (G : Num_100 P b) (i : Fin r) : b i ∈ P.completion_submodule := by
  rw [← G.fr.2]
  exact Submodule.subset_span ⟨i, rfl⟩

theorem Num_100.auxiliary_substitution_mem_completion (G : Num_100 P b) (β : Fin r → ℂ) : auxiliary_polynomial_substitution_1 b β ∈ P.completion_submodule :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (G.window_mem_completion_submodule i)

theorem Num_100.coordinates_linear_combination (G : Num_100 P b) (β : Fin r → ℂ) : co b (auxiliary_polynomial_substitution_1 b β) = β :=
  funext fun i => G.fr.1.inner_right_fintype β i

theorem Num_100.split (G : Num_100 P b) {z : Completion S} (hz : tensor_subspace_condition P.d' z) : ∃ u, TwoPointTestFunction P.d u (z - auxiliary_polynomial_substitution_1 b (co b z)) := by
  refine G.solve _ (G.eq_zero_of_recursive_divisibility _ ?_) fun s => ?_
  · rw [co_sub, G.coordinates_linear_combination, sub_self]
  · rw [inner_sub_right, hz s, (G.auxiliary_substitution_mem_completion _).2 s, sub_zero]

theorem Num_100.exists_polynomial_identity_parameter (G : Num_100 P b) {u a : Completion S} (hl : TwoPointTestFunction P.d u a) : co b a = 0 :=
  funext fun i => inner_eq_zero_symm.1 (inner_completion_eq_zero hl (G.window_mem_completion_submodule i).1)

theorem addition_formula_derivatives (G : Num_100 P b) (G₀ : Num_100 P₀ b₀) (f g : S →L[ℂ] S₀) (h : ∀ s, f (P.d s) = P₀.d (g s))
    {z : Completion S} (hz : tensor_subspace_condition P.d' z) : co b₀ (f.completion z) = operator_matrix_linear_map b₀ b f *ᵥ co b z := by
  obtain ⟨u, hu⟩ := G.split hz
  have := G₀.exists_polynomial_identity_parameter (two_point_test_completion_1 f g h hu)
  rwa [map_sub, co_sub, coordinates_completion_eq_matrix_mul_vec, sub_eq_zero] at this

theorem operator_matrix_comp (G : Num_100 P b) (G₀ : Num_100 P₀ b₀) (f g : S →L[ℂ] S₀) (h : ∀ s, f (P.d s) = P₀.d (g s))
    (b₁ : Fin r₁ → Completion S₁) (x : S₁ →L[ℂ] S) (hx : ∀ j, tensor_subspace_condition P.d' (x.completion (b₁ j))) :
    operator_matrix_linear_map b₀ b f * operator_matrix_linear_map b b₁ x = operator_matrix_linear_map b₀ b₁ (f ∘L x) := by
  ext i j
  have h1 := congrFun (addition_formula_derivatives G G₀ f g h (hx j)) i
  rw [← completion_comp_apply] at h1
  exact h1.symm

theorem tensor_subspace_completion (G : Num_100 P b) (G₀ : Num_100 P₀ b₀) (hI : P.ContinuousOperatorIsomorphism P₀ e e') {z : Completion S} (hz : tensor_subspace_condition P.d' z) :
    tensor_subspace_condition P₀.d' (e.completion z) := by
  rw [G₀.tensor_condition_completion_iff]
  intro s
  have h1 : ((P₀.d s : S₀) : Completion S₀) = e.completion ((P.d (e' s) : S) : Completion S) := by
    rw [ContinuousLinearMap.completion_apply_coe, hI.d, hI.right]
  rw [h1, completion_inner_sigma hI]
  exact (G.tensor_condition_completion_iff z).1 hz _

theorem sum_100 (G : Num_100 P b) (G₀ : Num_100 P₀ b₀) (hI : P.ContinuousOperatorIsomorphism P₀ e e') :
    (operator_matrix_linear_map b b₀ e')ᴴ * completion_tuple b P.σ * operator_matrix_linear_map b b₀ e' = completion_tuple b₀ P₀.σ := by
  ext i j
  have hz : ∀ j, tensor_subspace_condition P.d' (e'.completion (b₀ j)) := fun j => tensor_subspace_completion G₀ G (ordered_family_iso_symm hI) (G₀.window_mem_completion_submodule j).2
  obtain ⟨u1, h1⟩ := G.split (hz i)
  obtain ⟨mem_subfield_of_algebraic_sequence, h2⟩ := G.split (hz j)
  have a1 := inner_completion_eq_zero h1 ((G.tensor_condition_completion_iff _).1 (G.auxiliary_substitution_mem_completion (co b (e'.completion (b₀ j)))).2)
  have a2 := inner_eq_zero_symm.1 (inner_completion_eq_zero h2 ((G.tensor_condition_completion_iff _).1 (hz i)))
  have le_one_sub_inv_mul := completion_inner_sigma (ordered_family_iso_symm hI) (b₀ i) (b₀ j)
  rw [adjoint_intertwining_relation _ _ G.uniform_bound_self_adjoint_integral_matrix, map_sub, inner_sub_right] at a2
  rw [inner_sub_left] at a1
  rw [lifting_weight_le_relative_weight]
  show ⟪auxiliary_polynomial_substitution_1 b (co b (e'.completion (b₀ i))), P.σ.completion (auxiliary_polynomial_substitution_1 b (co b (e'.completion (b₀ j))))⟫_ℂ =
    ⟪b₀ i, P₀.σ.completion (b₀ j)⟫_ℂ
  linear_combination le_one_sub_inv_mul - a1 - a2

theorem lam (hS : eq_zero_of_commute_lefschetz_negative_weight) (U : Matrix (Fin r₀) (Fin r) ℂ) (U' : Matrix (Fin r) (Fin r₀) ℂ) (hU : U' * U = 1)
    (L Λ h : Matrix (Fin r) (Fin r) ℂ) (L₀ Λ₀ h₀ : Matrix (Fin r₀) (Fin r₀) ℂ) (s : LefschetzTriple L Λ h) (s₀ : LefschetzTriple L₀ Λ₀ h₀)
    (hL : U * L * U' = L₀) (hh : U * h * U' = h₀) : U * Λ * U' = Λ₀ := by
  have cm : ∀ x y : Matrix (Fin r) (Fin r) ℂ, U * x * U' * (U * y * U') = U * (x * y) * U' := fun x y => by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U' U, hU, Matrix.one_mul]
  have exists_integral_commutator_expansion : ∀ x y : Matrix (Fin r) (Fin r) ℂ,
      U * x * U' * (U * y * U') - U * y * U' * (U * x * U') = U * (x * y - y * x) * U' := fun x y => by
    rw [cm, cm, Matrix.mul_sub, Matrix.sub_mul]
  have h1 := exists_integral_commutator_expansion L Λ
  have h2 := exists_integral_commutator_expansion h Λ
  have e1 : L * Λ - Λ * L = h := s.lefschetz_commutator
  have e2 : h * Λ - Λ * h = (-2 : ℂ) • Λ := s.hΛ
  have h_loc_14527 : L₀ * Λ₀ - Λ₀ * L₀ = h₀ := s₀.lefschetz_commutator
  have h_loc_23276 : h₀ * Λ₀ - Λ₀ * h₀ = (-2 : ℂ) • Λ₀ := s₀.hΛ
  rw [hL, e1, hh] at h1
  rw [hh, e2, Matrix.mul_smul, Matrix.smul_mul] at h2
  generalize U * Λ * U' = Y at h1 h2 ⊢
  refine sub_eq_zero.1 (hS _ L₀ Λ₀ h₀ (Y - Λ₀) 1 s₀ ?_ ?_)
  · show L₀ * (Y - Λ₀) = (Y - Λ₀) * L₀
    rw [Matrix.mul_sub, Matrix.sub_mul, ← sub_eq_zero]
    have : L₀ * Y - L₀ * Λ₀ - (Y * L₀ - Λ₀ * L₀) = (L₀ * Y - Y * L₀) - (L₀ * Λ₀ - Λ₀ * L₀) := by abel
    rw [this, h1, h_loc_14527, sub_self]
  · show h₀ * (Y - Λ₀) - (Y - Λ₀) * h₀ = (-(((1 : ℕ) : ℂ) + 1)) • (Y - Λ₀)
    have c : (-(((1 : ℕ) : ℂ) + 1)) = -2 := by norm_num
    rw [c, Matrix.mul_sub, Matrix.sub_mul, smul_sub, ← h2, ← h_loc_23276]
    abel

end analytic_slice_decomposition

open analytic_slice_decomposition in
theorem matrix_continuity_of_algebra : eq_zero_of_commute_lefschetz_negative_weight → continuous_matrix_condition_1 → matrix_continuity_condition → matrix_continuity_condition_4 → matrix_continuity_condition_1 → matrix_family_continuity_condition := by
  intro hS hK hSt hSo hM S _ _ P S₀ _ _ P₀ e e' r r₀ b b₀ hP hP₀ hI hb hb₀
  have G := lie_word_functional_of_index_bounds hK hSo hM hP hb
  have G₀ := lie_word_functional_of_index_bounds hK hSo hM hP₀ hb₀
  obtain ⟨-, hd, -, -, -, h_loc_16077, h_loc_20700, -⟩ := hK S P hP.1
  obtain ⟨-, m1, h_arg_11868, -, -, -, h_arg_4368, -⟩ := hM S P hP r b hb
  obtain ⟨-, h_arg_897, -, -, -, -, h_arg_9722, -, -, h_arg_3079, -⟩ := hM S₀ P₀ hP₀ r₀ b₀ hb₀
  obtain ⟨st, keep⟩ := hSt S P hP
  have hz : ∀ j, tensor_subspace_condition P.d' (e'.completion (b₀ j)) := fun j => tensor_subspace_completion G₀ G (ordered_family_iso_symm hI) (G₀.window_mem_completion_submodule j).2
  have hz₀ : ∀ j, tensor_subspace_condition P₀.d' (e.completion (b j)) := fun j => tensor_subspace_completion G G₀ hI (G.window_mem_completion_submodule j).2
  have h_loc_12483 : operator_matrix_linear_map b₀ b e * operator_matrix_linear_map b b₀ e' = 1 := by
    have h1 : e ∘L e' = 1 := ContinuousLinearMap.ext hI.right
    rw [operator_matrix_comp G G₀ e e hI.d b₀ e' hz, h1]
    exact h_arg_897
  have h_loc_21010 : operator_matrix_linear_map b b₀ e' * operator_matrix_linear_map b₀ b e = 1 := by
    have h1 : e' ∘L e = 1 := ContinuousLinearMap.ext hI.left
    rw [operator_matrix_comp G₀ G e' e' (ordered_family_iso_symm hI).d b e hz₀, h1]
    exact m1
  have hr : ∀ j, rep b₀ b e e' j = e.completion (auxiliary_polynomial_substitution_1 b fun l => operator_matrix_linear_map b b₀ e' l j) := fun _ => rfl
  have exists_alg_equiv_of_fixed_values : ∀ y ∈ P.hypersurface_bound_of_jacobian, ∀ y' : S →L[ℂ] S, (∀ s, y (P.d s) = P.d (y' s)) →
      operator_matrix_linear_map b₀ b e * completion_tuple b y * operator_matrix_linear_map b b₀ e' = completion_tuple b₀ (compare_local_sections e e' y) := by
    intro y hy y' h
    have h1 : operator_matrix_linear_map b₀ b e * completion_tuple b y = operator_matrix_linear_map b₀ b (e ∘L y) :=
      operator_matrix_comp G G₀ e e hI.d b y fun j => (keep y hy _ (G.window_mem_completion_submodule j)).2
    rw [h1]
    exact operator_matrix_comp G G₀ (e ∘L y) (e ∘L y') (fun s => by simp [h, hI.d]) b₀ e' hz
  refine ⟨?_, h_loc_12483, h_loc_21010, sum_100 G G₀ hI, fun s hs => ?_, fun y i j => ?_, fun j => ⟨?_, fun y hy => ?_⟩, fun hN => ?_⟩
  · have t := Matrix.trace_mul_comm (operator_matrix_linear_map b₀ b e) (operator_matrix_linear_map b b₀ e')
    rw [h_loc_12483, h_loc_21010, Matrix.trace_one, Matrix.trace_one] at t
    simpa using t.symm
  · have hp : tensor_subspace_condition P.d' (s : Completion S) := (G.tensor_condition_completion_iff _).2 fun t => by
      rw [ContinuousLinearMap.completion_apply_coe, Completion.inner_coe]
      have := hP.1.d_skew_adjoint t s
      rw [hs] at this
      simpa [ComplexOperatorData.Q] using this
    have := addition_formula_derivatives G G₀ e e hI.d hp
    rwa [ContinuousLinearMap.completion_apply_coe] at this
  · have h1 : completion_tuple b₀ P₀.σ * (operator_matrix_linear_map b₀ b e * completion_tuple b y * operator_matrix_linear_map b b₀ e') =
        (operator_matrix_linear_map b b₀ e')ᴴ * completion_tuple b (P.σ * y) * operator_matrix_linear_map b b₀ e' := by
      rw [← sum_100 G G₀ hI, ((h_arg_11868 _ h_loc_16077).1 y).1]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (operator_matrix_linear_map b b₀ e') (operator_matrix_linear_map b₀ b e), h_loc_21010, Matrix.one_mul]
    rw [h1, lifting_weight_le_relative_weight, completion_mul_apply, completion_mul_apply, completion_compare_local_sections_1, hr i, hr j, exists_form_preserving_matrix e' e hI.left, completion_inner_sigma hI]
  · obtain ⟨u, hu⟩ := G.split (hz j)
    have := two_point_test_completion_1 e e hI.d (two_point_test_neg hu)
    rw [neg_sub, map_sub, exists_form_preserving_matrix e e' hI.right] at this
    exact ⟨_, this⟩
  · rw [completion_compare_local_sections_1, hr j, exists_form_preserving_matrix e' e hI.left]
    have := two_point_test_completion_1 e e hI.d (two_point_test_of_completion hd ((st _).1.1 (keep y hy _ (G.auxiliary_substitution_mem_completion fun l => operator_matrix_linear_map b b₀ e' l j))))
    rwa [map_zero] at this
  · have hL : operator_matrix_linear_map b₀ b e * completion_tuple b P.L * operator_matrix_linear_map b b₀ e' = completion_tuple b₀ P₀.L := by
      rw [exists_alg_equiv_of_fixed_values P.L (Algebra.subset_adjoin (by simp)) P.L fun s => LinearMap.congr_fun hP.1.LocalMatrixAlgebraData.eq s]
      have := (h_arg_3079 P₀.d (by simp)).2.1 _ hN
      rwa [map_sub, sub_eq_zero] at this
    have hh : operator_matrix_linear_map b₀ b e * completion_tuple b P.h * operator_matrix_linear_map b b₀ e' = completion_tuple b₀ P₀.h := by
      have h0 : zpow_mul_mem_padic_int_iff P.h * P.d - P.d * zpow_mul_mem_padic_int_iff P.h = (1 : ℂ) • P.d := hP.1.hd
      have h2 : compare_local_sections e e' P.h = P₀.h := ContinuousLinearMap.ext fun u => by
        show e (P.h (e' u)) = P₀.h u
        rw [hI.h, hI.right]
      rw [exists_alg_equiv_of_fixed_values P.h h_loc_20700 (P.h + 1) fun s => ?_, h2]
      have h1 : P.h (P.d s) - P.d (P.h s) = (1 : ℂ) • P.d s := LinearMap.congr_fun h0 s
      rw [one_smul, sub_eq_iff_eq_add] at h1
      show P.h (P.d s) = P.d (P.h s + s)
      rw [map_add, h1, add_comm]
    exact ⟨hL, lam hS _ _ h_loc_21010 _ _ _ _ _ _ h_arg_4368 h_arg_9722 hL hh⟩

end ProjectiveVarieties_1.centralizes_rational_vector
