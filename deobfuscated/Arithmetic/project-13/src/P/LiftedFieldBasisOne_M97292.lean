import P.TranslatedFrame_M71539

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1
open Ari_102.Pri_101 (RelatedMatrixImages SquareCornerBounds induced_element_map)

namespace residue_matrix_bound_2

variable {p : ℕ} [Fact p.Prime]

theorem lifted_field_basis_one (σ : Type) [Fintype σ] [DecidableEq σ] : IntegralDifferentialBasis (1 : Matrix σ σ (witt_vector_ring p)) := by
  have key : (fun α l => ((1 : Matrix σ σ (witt_vector_ring p)) α l).coeff 0) = fun α =>
      Pi.single α (1 : PrimeLocalAnalysis.padic_matrix_set_transform p) := by
    funext α l
    by_cases h : α = l
    · subst h; simp
    · simp [Matrix.one_apply_ne h, Ne.symm h]
  unfold IntegralDifferentialBasis
  rw [key]
  convert (Pi.basisFun (PrimeLocalAnalysis.padic_matrix_set_transform p) σ).linearIndependent using 1
  funext α
  rw [Pi.basisFun_apply]

theorem nonpos_of_quadratic_epsilon_bound {t c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ ε > 0, ε ≤ 1 → t ≤ c * ε + d * ε * ε) :
    t ≤ 0 := by
  refine le_of_forall_pos_le_add fun e he => ?_
  set ε := min 1 (e / (c + d + 1))
  have hpos : 0 < ε := lt_min one_pos (div_pos he (by linarith))
  have h1 : ε ≤ 1 := min_le_left _ _
  have h2 : ε ≤ e / (c + d + 1) := min_le_right _ _
  have h3 : ε * (c + d + 1) ≤ e := (le_div_iff₀ (by linarith)).1 h2
  have h4 : d * ε * ε ≤ d * ε := by
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hd hpos.le)
    linarith
  have := h ε hpos h1
  nlinarith

theorem cone_pairing_error_bound {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] (x y x' y' : X)
    {ε : ℝ} (hx : dist x' x ≤ ε) (hy : dist y' y ≤ ε) :
    |matrix_family_bilinear_form x y - matrix_family_bilinear_form x' y'| ≤ isi_100 x * ε + (isi_100 y + ε) * ε := by
  have first : |matrix_family_bilinear_form x y - matrix_family_bilinear_form x y'| ≤ isi_100 x * ε :=
    (pairing_sub_profile_bound x y y').trans (mul_le_mul_of_nonneg_left (by rwa [dist_comm]) (matrix_norm_nonneg x))
  have hny : isi_100 y' ≤ isi_100 y + ε := by
    have := dist_triangle y' y 0
    simp only [MetricCone.isi_100] at *
    linarith
  have second : |matrix_family_bilinear_form x y' - matrix_family_bilinear_form x' y'| ≤ (isi_100 y + ε) * ε := by
    rw [matrix_family_pairing_comm x y', matrix_family_pairing_comm x' y']
    exact (pairing_sub_profile_bound y' x x').trans
      (mul_le_mul hny (by rwa [dist_comm]) dist_nonneg ((matrix_norm_nonneg y').trans hny))
  calc |matrix_family_bilinear_form x y - matrix_family_bilinear_form x' y'| = |(matrix_family_bilinear_form x y - matrix_family_bilinear_form x y') + (matrix_family_bilinear_form x y' - matrix_family_bilinear_form x' y')| := by ring_nf
    _ ≤ |matrix_family_bilinear_form x y - matrix_family_bilinear_form x y'| + |matrix_family_bilinear_form x y' - matrix_family_bilinear_form x' y'| := abs_add_le _ _
    _ ≤ isi_100 x * ε + (isi_100 y + ε) * ε := add_le_add first second

end residue_matrix_bound_2

open residue_matrix_bound_2 in
theorem modular_matrix_bound_holds : residue_matrix_bound_2 := by
  intro h_loc_4797 p _ _ W n ζ ξ κ _ _ hex h_loc_17530 trace_bound_of_entry_bounds A σ _ _ _ _ Z w a b int_109 hw
  obtain ⟨κ₁, l, h_ne_zero_31⟩ := hex.zeta
  obtain ⟨E, hE, h_loc_19040⟩ := trace_bound_of_entry_bounds (I := Bool) (τ := fun _ => σ) Z w
      (fun _ => (1 : Matrix σ σ (witt_vector_ring p)))
    (fun i => if i then a else b) int_109 hw fun _ => lifted_field_basis_one σ
  have hG := h_ne_zero_31.gram E a b hE
  set G := ∑ x, ∑ y, (a x : ℝ) * number_field_zeta_condition.sum_100 σ n κ x y * b y
  have key : ∀ ε > 0, ε ≤ 1 → |matrix_family_bilinear_form (ξ Z w a) (ξ Z w b) - G| ≤
      (isi_100 (ξ Z w a) + isi_100 (ξ Z w b)) * ε + 1 * ε * ε := by
    intro ε hε _
    obtain ⟨Φ, Ψ, hΦ, hΨ, _, hN⟩ := h_loc_19040 ε hε
    have h_loc_13932 : ∀ c : σ × Fin n → ℝ≥0, SquareCornerBounds (induced_element_map hΦ (ξ E 1 c)) (ξ Z w c) ε →
        dist (induced_element_map hΦ (ζ E c)) (ξ Z w c) ≤ ε := fun c h => by
      rw [h_loc_17530.base E c hE] at h
      exact (h_loc_4797 p W.M fun _ => induced_element_map hΦ (ζ E c)).2.2 _ _ ε W.mass hε.le h
    have adjoin_bound_of_polynomial_relation := h_loc_13932 a (by simpa using hN true)
    have pulled_back_operator_condition := h_loc_13932 b (by simpa using hN false)
    have hip : matrix_family_bilinear_form (induced_element_map hΦ (ζ E a)) (induced_element_map hΦ (ζ E b)) = G := by
      rw [Fin_101.pairing_map_map]; exact hG
    have := cone_pairing_error_bound (ξ Z w a) (ξ Z w b) _ _ adjoin_bound_of_polynomial_relation pulled_back_operator_condition
    rw [hip] at this
    nlinarith
  have h0 := nonpos_of_quadratic_epsilon_bound (add_nonneg (matrix_norm_nonneg _) (matrix_norm_nonneg _)) zero_le_one key
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1
open Ari_102.Pri_101 (RelatedMatrixImages SquareCornerBounds induced_element_map)

namespace residue_matrix_relation

variable {p : ℕ} [Fact p.Prime]

theorem eq_of_square_corner_bounds {L : Type*} [CompleteValuedLattice L] {x y : Mri_100 L} (h : ∀ ε > 0, SquareCornerBounds x y ε) : x = y := by
  have le : ∀ {x y : Mri_100 L}, (∀ ε > 0, SquareCornerBounds x y ε) → ∀ a, x.step a ≤ y.step a := fun {x y} h a => by
    rw [y.left a]
    exact le_iInf₂ fun b hb => by simpa [sub_sub_cancel] using (h (a - b) (sub_pos.2 hb)).1 a
  exact Mri_100.ext (funext fun a => le_antisymm (le h a) (le (fun ε hε => (h ε hε).symm) a))

theorem siegel_uniformization_restrict {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    {q : ℕ} [NeZero q] {E : σ → characteristic_locus → ZMod q}
    (hE : siegel_uniformization_1 fun ω α => E α ω) (i : τ ↪ σ) : siegel_uniformization_1 fun ω k => E (i k) ω := by
  classical
  let f : (σ → ZMod q) →+ (τ → ZMod q) :=
    { toFun := fun g k => g (i k), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g =>
    ⟨Function.extend i g 0, funext fun k => i.injective.extend_apply g 0 k⟩
  exact hE.comp (PrimeLocalAnalysis.prime_condition_of_surjective f hf)

theorem lifted_basis_of_coeff_zero {σ τ : Type} [Fintype σ] [DecidableEq σ] (i : τ ↪ σ)
    (M : Matrix τ σ (witt_vector_ring p))
    (h : ∀ k α, (M k α).coeff 0 = if α = i k then 1 else 0) : IntegralDifferentialBasis M := by
  have e : (fun k α => (M k α).coeff 0) = fun k => Pi.basisFun (PrimeLocalAnalysis.padic_matrix_set_transform p) σ (i k) := by
    funext k α
    rw [h, Pi.basisFun_apply, Pi.single_apply]
  unfold IntegralDifferentialBasis
  rw [e]
  exact (Pi.basisFun _ σ).linearIndependent.comp _ i.injective

end residue_matrix_relation

open residue_matrix_relation in
theorem residue_matrix_relation_holds : residue_matrix_relation := by
  intro _ p _ _ W n ζ ξ κ _ _ ex rule tr A σ τ _ _ _ _ Z w i a int_109 hw ha
  classical
  obtain ⟨_, _, hζ⟩ := ex.zeta
  let S : Matrix τ σ ℤ := (1 : Matrix σ σ ℤ).submatrix i id
  let a' : τ × Fin n → ℝ≥0 := fun q => a (i q.1, q.2)
  let T : Bool → Type := fun b => cond b τ σ
  let rational_box_approximation_of_coordinates : ∀ b, Fintype (T b) := fun b => by cases b <;> (dsimp only [T, cond]; infer_instance)
  let L : ∀ b, Matrix (T b) σ (witt_vector_ring p) := fun b => match b with
    | false => (1 : Matrix σ σ (witt_vector_ring p))
    | true => S.map (Int.cast : ℤ → witt_vector_ring p)
  let b : ∀ b, T b × Fin n → ℝ≥0 := fun b => match b with
    | false => a
    | true => a'
  have valuation_specialization_of_finite_generation : IntegralDifferentialBasis (S.map (Int.cast : ℤ → witt_vector_ring p)) := lifted_basis_of_coeff_zero i _ fun k α => by
    by_cases h : α = i k <;> simp [S, Matrix.one_apply, h, eq_comm]
  have quadratic_form_column_eq_one : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ], IntegralDifferentialBasis (1 : Matrix ρ ρ (witt_vector_ring p)) :=
      fun {ρ} _ _ =>
    lifted_basis_of_coeff_zero (Function.Embedding.refl ρ) _ fun k α => by
      by_cases h : α = k <;> simp [Matrix.one_apply, h, Ne.symm]
  obtain ⟨E, hE, mab_100⟩ := tr Z w L b int_109 hw fun b => by cases b; exacts [quadratic_form_column_eq_one, valuation_specialization_of_finite_generation]
  have h_loc_24041 : siegel_uniformization_1 fun ω k => E (i k) ω := siegel_uniformization_restrict hE i
  have pro_100 : (fun k ω => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω) = fun k => E (i k) := by
    funext k ω
    simp [S, Matrix.one_apply]
  have hU : siegel_uniformization_1 fun ω k => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω := by
    convert h_loc_24041 using 3 with ω k
    exact congrFun (congrFun pro_100 k) ω
  have pulled := rule.pull E S (1 : Matrix τ τ (witt_vector_ring p)) a' hE hU quadratic_form_column_eq_one
  rw [pro_100, rule.base _ a' h_loc_24041, Matrix.one_mul] at pulled
  have base := rule.base E a hE
  have h_loc_13410 : S.map (Int.cast : ℤ → witt_vector_ring p) * w = w.submatrix i id := by
    ext k l
    simp [S, Matrix.mul_apply, Matrix.one_apply]
  have sub := hζ.sub E i a hE ha
  refine eq_of_square_corner_bounds fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hn'⟩ := mab_100 (ε / 2) (half_pos hε)
  have h0 : SquareCornerBounds (induced_element_map hΦ (ζ E a)) (ξ Z w a) (ε / 2) := by
    have := hn' false
    rw [← base]
    simpa [L, b, Matrix.one_mul] using this
  have h1 : SquareCornerBounds (induced_element_map hΦ (ζ E a)) (ξ Z (w.submatrix i id) a') (ε / 2) := by
    have e : ζ E a = ξ E (S.map (Int.cast : ℤ → witt_vector_ring p)) a' := sub.trans pulled
    rw [e, ← h_loc_13410]
    simpa [L, b] using hn' true
  simpa [add_halves] using h0.symm.trans h1

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1
open Ari_102.Pri_101 (RelatedMatrixImages SquareCornerBounds induced_element_map)

namespace residue_ring_matrix_condition_1

variable {p : ℕ} [Fact p.Prime]

theorem lifted_basis_of_is_unit_det {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (witt_vector_ring p))
    (hM : IsUnit M.det) : IntegralDifferentialBasis M := by
  have unit : IsUnit (WittVector.constantCoeff.mapMatrix M) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact hM.map _
  exact Matrix.linearIndependent_rows_of_isUnit unit

theorem eq_of_square_corner_bounds (h_loc_4797 : prime_measure_square_corner_bounds) {M : Fin_101.{0} (PrimeLocalAnalysis.padic_matrix_set_transform p)} {x y : M.F}
    (h : ∀ ε > 0, SquareCornerBounds x y ε) : x = y := by
  have hx : filtration_converges_at_prime p (fun _ => x) x := ⟨0, Eventually.of_forall fun _ => by
    simpa using Pri_101.SquareCornerBounds.exists_root_reflection_matrix x le_rfl⟩
  have hy : filtration_converges_at_prime p (fun _ => x) y := ⟨1, Eventually.of_forall fun D =>
    h _ (by have : (0 : ℝ) < (p : ℝ) ^ D :=
              pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D; positivity)⟩
  exact (h_loc_4797 p M (fun _ => x)).2.1 x y hx hy

end residue_ring_matrix_condition_1

open residue_ring_matrix_condition_1 in
theorem residue_matrix_criterion : residue_ring_matrix_condition_1 := by
  intro h_loc_4797 p _ _ W n ζ ξ κ _ _ _ h_loc_17530 hT σ _ _ M a hM hbase A _ _ Z w int_109 hw
  obtain ⟨E, hE, h_loc_19040⟩ := hT (I := Bool) (τ := fun _ => σ) Z w (fun b => bif b then M else 1)
      (fun _ => a) int_109 hw
    (fun b => by cases b
                 · exact lifted_basis_of_is_unit_det 1 (by simp)
                 · exact lifted_basis_of_is_unit_det M hM)
  have sta_101 : ξ E M a = ξ E 1 a := (hbase E hE).trans (h_loc_17530.base E a hE).symm
  refine eq_of_square_corner_bounds h_loc_4797 fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hi⟩ := h_loc_19040 (ε / 2) (half_pos hε)
  have top := hi true
  have bot := hi false
  simp only [Bool.cond_true, Bool.cond_false, Matrix.one_mul] at top bot
  rw [sta_101] at top
  simpa using (top.symm.trans bot)

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1
open Ari_102.Pri_101 (SquareCornerBounds unit_action_hom Sig_100)

namespace teichmuller_diagonal_identity_1

variable {p : ℕ} [Fact p.Prime]

def witt_unit_matrix {σ : Type} [DecidableEq σ] (s : Finset σ) (t : σ → (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ) :
    Matrix σ σ (witt_vector_ring p) :=
  Matrix.diagonal fun α => if α ∈ s then WittVector.teichmuller p (t α : PrimeLocalAnalysis.padic_matrix_set_transform p) else 1

theorem witt_unit_matrix_empty {σ : Type} [DecidableEq σ] (t : σ → (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ) :
    witt_unit_matrix ∅ t = 1 := by
  simp [witt_unit_matrix]

theorem witt_unit_matrix_univ {σ : Type} [Fintype σ] [DecidableEq σ] (t : σ → (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ) :
    witt_unit_matrix Finset.univ t = Matrix.diagonal fun α =>
        WittVector.teichmuller p (t α : PrimeLocalAnalysis.padic_matrix_set_transform p) := by
  simp [witt_unit_matrix]

theorem witt_unit_matrix_insert [NeZero p] {σ : Type} [DecidableEq σ] {s : Finset σ} {β : σ}
    (hβ : β ∉ s)
    (t : σ → (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ) : witt_unit_matrix (insert β s) t =
        scale_witt_column β (t β) (witt_unit_matrix s t) := by
  ext α k
  by_cases hk : k = β
  · subst hk
    by_cases hα : α = k
    · subst hα
      simp [witt_unit_matrix, scale_witt_column, hβ]
    · simp [witt_unit_matrix, scale_witt_column, Matrix.diagonal_apply_ne _ hα]
  · simp [witt_unit_matrix, scale_witt_column, hk, Matrix.diagonal_apply]
    split_ifs <;> simp_all

theorem witt_unit_matrix_basis [NeZero p] {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    (t : σ → (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ) :
    IntegralDifferentialBasis (witt_unit_matrix s t) := by
  let u : σ → (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ := fun α => if α ∈ s then t α else 1
  have e : (fun α l => (witt_unit_matrix s t α l).coeff 0) = u • fun α =>
      Pi.basisFun (PrimeLocalAnalysis.padic_matrix_set_transform p) σ α := by
    funext α l
    by_cases hα : α = l
    · subst hα
      by_cases hs : α ∈ s <;> simp [witt_unit_matrix, u, hs, Units.smul_def]
    · have hl : l ≠ α := Ne.symm hα
      simp [witt_unit_matrix, u, Matrix.diagonal_apply_ne _ hα, hl]
  unfold IntegralDifferentialBasis
  rw [e]
  exact (Pi.basisFun (PrimeLocalAnalysis.padic_matrix_set_transform p) σ).linearIndependent.units_smul u

theorem eq_of_square_corner_bounds_1 (lim : prime_measure_square_corner_bounds) {M : Fin_101.{0} (PrimeLocalAnalysis.padic_matrix_set_transform p)} (N : Sig_100 M) {y z : M.F}
    (hy : N.weighted_witt_matrix_condition y)
    (s : ℕ → (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ) (h : filtration_converges_at_prime p (fun D => unit_action_hom (N.tor p D (s D)) • y) z) :
        z = y := by
  have fix : (fun D => unit_action_hom (N.tor p D (s D)) • y) = fun _ => y :=
    funext fun D => Ari_102.Pri_101.uni_112 fun a => Sig_100.sta_104 (hy a) _
  rw [fix] at h
  have const : filtration_converges_at_prime p (fun _ => y) y := ⟨0, .of_forall fun _ => SquareCornerBounds.exists_root_reflection_matrix y (by simp)⟩
  exact (lim p M fun _ => y).2.1 z y h const

end teichmuller_diagonal_identity_1

open teichmuller_diagonal_identity_1 in
theorem modular_matrix_criterion_aux : teichmuller_diagonal_identity_1 := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hR _ σ _ _ E a t hE
  have key : ∀ s : Finset σ, ξ E (witt_unit_matrix s t) a = ζ E a := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [witt_unit_matrix_empty]; exact hR.base E a hE
    | insert β s hβ ih =>
      obtain ⟨N, h_le_267, h_loc_20120⟩ := hR.witt_transform_of_linear_independent E β hE
      have h := h_loc_20120 (witt_unit_matrix s t) a (t β) (witt_unit_matrix_basis s t)
      beta_reduce at h h_le_267
      rw [ih, ← witt_unit_matrix_insert hβ] at h
      exact eq_of_square_corner_bounds_1 lim N (h_le_267 a) _ h
  simpa [witt_unit_matrix_univ] using key Finset.univ

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100

end

end

section

open scoped NNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1

namespace row_add_invariance_criterion

def elementary_matrix {R σ : Type} [CommRing R] [DecidableEq σ] (α γ : σ) (c : R) : Matrix σ σ R :=
  (1 : Matrix σ σ R).updateRow α (Pi.single α (1 : R) + c • (Pi.single γ (1 : R) : σ → R))

theorem det_elementary_matrix {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ)
    (c : R) :
    (elementary_matrix α γ c).det = 1 := by
  have height_bihomogeneous_le : ∀ k : σ, (Pi.single k (1 : R) : σ → R) = (1 : Matrix σ σ R) k := by
    intro k
    ext l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  unfold elementary_matrix
  rw [height_bihomogeneous_le α, height_bihomogeneous_le γ, Matrix.det_updateRow_add_smul_self _ h, Matrix.det_one]

theorem update_row_eq_elementary_mul {R σ A : Type} [CommRing R] [Fintype σ] [DecidableEq σ]
    (w : Matrix σ A R)
    (α γ : σ) (c : R) : w.updateRow α (w α + c • w γ) = elementary_matrix α γ c * w := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [elementary_matrix, Matrix.mul_apply, Matrix.updateRow_self, Pi.single_apply,
        Finset.sum_add_distrib,
      add_mul]
  · simp [elementary_matrix, Matrix.mul_apply, Matrix.updateRow_ne hk, Matrix.one_apply]

end row_add_invariance_criterion

theorem modular_rank_estimate : row_add_invariance_criterion := by
  intro hN h_loc_6413 hSB p _ _ W n ζ ξ κ hn hp hex h_loc_17530 hT hU A σ _ _ _ _ Z w a α γ i χ eva_108 int_109 hw h_loc_9611
  rw [row_add_invariance_criterion.update_row_eq_elementary_mul]
  refine h_loc_6413 hN p W n ζ ξ κ hn hp hex h_loc_17530 hT
      (row_add_invariance_criterion.elementary_matrix α γ ((p : witt_vector_ring p) ^ i * χ)) a ?_ ?_ Z w int_109 hw
  · rw [row_add_invariance_criterion.det_elementary_matrix eva_108]
    exact isUnit_one
  · intro E hE
    exact hSB hN p W n ζ ξ κ hn hp hex h_loc_17530 hT hU E a α γ i χ eva_108 hE h_loc_9611

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100

end

end
