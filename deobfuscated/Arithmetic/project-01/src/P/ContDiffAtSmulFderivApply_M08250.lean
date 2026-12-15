import Mathlib
import P.CoeffMulSubExtremesMem_M78787

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ContinuousDifferentiability_1.K.ContinuousDifferentials

open Metric Set Module ContinuousDerivative_3 ContinuousDifferential_2 DifferentialContinuity_1 DifferentiableMaps_1 LinearApproximation

theorem generated_degree_of_nonvanishing_family {X I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {C : ScaledLaurentMonomialData X} {b : ℕ → ℕ} (hC : Smooth_1 C) (h : differential_valuation_family_bound C b) (g : I → X → ℝ) (hg : ∀ i, GeneratedDegreeBound C 2 (g i))
    (h0 : ∀ i, ∀ x ∈ C.U, g i x ≠ 0) (T : Finset I) :
    Smooth_1 ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩ ∧
      differential_valuation_family_bound ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩ (fun M => b (M + 5 * T.card)) := by
  classical
  have hS : ∀ T : Finset I, Smooth_1 ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩ := fun T =>
    ⟨hC.1, by
      rintro f (hf | ⟨i, -, rfl⟩)
      · exact hC.2 f hf
      · exact (cont_diff_on_of_generated_degree hC (hg i)).inv (h0 i)⟩
  refine ⟨hS T, ?_⟩
  induction T using Finset.induction_on with
  | empty => exact differential_bound_restrict (C := C) rfl (by rintro f (hf | ⟨i, hi, -⟩); exacts [hf, by simp at hi]) h
  | insert a T ha ih =>
    have := differential_valuation_shift_bound (hS T) (prime_mul_degree_le_finrank (C := C) (C' := ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩)
      (fun _ hx => hx) (fun _ hf => Or.inl hf) (hg a)) ih
    refine differential_bound_mono (b := fun M => b (M + 2 + 3 + 5 * T.card))
      (fun M => le_of_eq (by rw [Finset.card_insert_of_notMem ha]; congr 1; ring)) (differential_bound_restrict ?_ ?_ this)
    · ext x
      exact ⟨fun hx => ⟨hx, h0 a x hx⟩, fun hx => hx.1⟩
    · rintro f (hf | ⟨i, hi, rfl⟩)
      · exact Or.inr (Or.inl hf)
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)

variable {ι : Type}

def lie_word_valuation_family (L : List (Mie_100 ι)) : ScaledLaurentMonomialData (ι → ℝ) := ⟨univ, range (fun (i : ι) (x : ι → ℝ) => x i) ∪ {f | f ∈ L}⟩

theorem one_mem_lie_word_span (L : List (Mie_100 ι)) : (1 : Mie_100 ι) ∈ W L := Submodule.subset_span (Or.inl (Or.inl rfl))

theorem mem_pow_of_le (L : List (Mie_100 ι)) {d e : ℕ} (h : d ≤ e) {f : Mie_100 ι} (hf : f ∈ W L ^ d) : f ∈ W L ^ e := by
  induction e, h using Nat.le_induction with
  | base => exact hf
  | succ e _ ih => rw [pow_succ, ← mul_one f]; exact Submodule.mul_mem_mul ih (one_mem_lie_word_span L)

theorem lie_word_mem_pow_1 {L : List (Mie_100 ι)} {d : ℕ} {f : Mie_100 ι} (h : GeneratedDegreeBound (lie_word_valuation_family L) d f) : f ∈ W L ^ d := by
  induction h with
  | const c => rw [pow_zero]; exact Submodule.mem_one.2 ⟨c, rfl⟩
  | gen hg =>
    rw [pow_one]
    exact Submodule.subset_span (hg.elim (fun h => Or.inl (Or.inr h)) Or.inr)
  | add _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
  | mul _ _ h1 h2 => rw [pow_add]; exact Submodule.mul_mem_mul h1 h2
  | mono hle _ h1 => exact mem_pow_of_le L hle h1
  | congr he _ h1 => rwa [funext fun x => he x (mem_univ x)]

theorem generated_degree_bound_of_mem_pow {L : List (Mie_100 ι)} (d : ℕ) : ∀ f ∈ W L ^ d, GeneratedDegreeBound (lie_word_valuation_family L) d f := by
  have h1 : ∀ f ∈ W L, GeneratedDegreeBound (lie_word_valuation_family L) 1 f := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      rcases hf with (rfl | hf) | hf
      exacts [.mono (by omega) (.const 1), .gen (Or.inl hf), .gen (Or.inr hf)]
    | zero => exact .mono (by omega) (.const 0)
    | add _ _ _ _ a b => exact .add a b
    | smul c _ _ a => exact generated_degree_const_mul a c
  induction d with
  | zero =>
    intro f hf
    rw [pow_zero] at hf
    obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hf
    exact .const c
  | succ d ih =>
    intro f hf
    rw [pow_succ] at hf
    exact Submodule.mul_induction_on hf (fun m hm n hn => .mul (ih m hm) (h1 n hn)) fun _ _ a b => .add a b

theorem cyclic_ratio_mem {ν : Type} (e₁ e₂ : ν → ι) (x : ι → ℝ) (n : ν) : shifted_cyclic_ratio e₁ e₂ x n ∈ EllipticFunctionArithmetic.matrix_point_compatibility :=
  lt_trans (by norm_num) (complex_phase_bounds _ _).2

def lie_word_compatibility {ν : Type} (e₁ e₂ : ν → ι) (L : List (Mie_100 ι)) : Prop :=
  ∀ φ, φ ∈ L ↔ ∃ n, ∃ h ∈ growth_subalgebra, φ = fun x => h (shifted_cyclic_ratio e₁ e₂ x n)

theorem generated_degree_bound_comp_shift {ν : Type} {e₁ e₂ : ν → ι} {L : List (Mie_100 ι)} (hL : lie_word_compatibility e₁ e₂ L) (n : ν) {d : ℕ} {f : ℂ → ℝ}
    (h : GeneratedDegreeBound ad_on_lower_blocks d f) : GeneratedDegreeBound (lie_word_valuation_family L) d (fun x => f (shifted_cyclic_ratio e₁ e₂ x n)) :=
  generated_degree_bound_comp (C := ad_on_lower_blocks) (D := lie_word_valuation_family L) (fun x => shifted_cyclic_ratio e₁ e₂ x n) (fun x _ => cyclic_ratio_mem e₁ e₂ x n)
    (fun g hg => Or.inr ((hL _).2 ⟨n, g, hg, rfl⟩)) h

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem cont_diff_shifted_cyclic_ratio {ν : Type} (e₁ e₂ : ν → ι) (n : ν) (k : ℕ) : ContDiff ℝ k (fun x => shifted_cyclic_ratio e₁ e₂ x n) :=
  (cont_diff_complex_phase k).comp (f := fun x : ι → ℝ => (x (e₁ n), x (e₂ n))) (by fun_prop)

omit [DecidableEq ι] in
theorem cont_diff_at_smul_fderiv_apply (eventually_eq_of_equal_invariants : complex_block_matrix) {ν : Type} {e₁ e₂ : ν → ι} {L : List (Mie_100 ι)} (hL : lie_word_compatibility e₁ e₂ L) {φ : Mie_100 ι}
    (hφ : φ ∈ L) (k : ℕ) : ContDiff ℝ k φ := by
  obtain ⟨n, h, hh, rfl⟩ := (hL φ).1 hφ
  exact (cont_diff_on_growth_algebra eventually_eq_of_equal_invariants hh k).comp_contDiff (cont_diff_shifted_cyclic_ratio e₁ e₂ n k) fun x => cyclic_ratio_mem e₁ e₂ x n

theorem exists_injective_aeval_in_adjoin (eventually_eq_of_equal_invariants : complex_block_matrix) {ν : Type} {e₁ e₂ : ν → ι} {L : List (Mie_100 ι)} (hL : lie_word_compatibility e₁ e₂ L) {S : ℕ}
    (hS : 16 ≤ S) : lie_word_list_condition S L := by
  intro φ hφ
  refine ⟨cont_diff_at_smul_fderiv_apply eventually_eq_of_equal_invariants hL hφ, fun j => ?_⟩
  obtain ⟨n, h, hh, rfl⟩ := (hL φ).1 hφ
  have bracket_quadratic_form_le : GeneratedDegreeBound ad_on_lower_blocks 2 (fun z => 1 + (-1) * (z.re * z.re)) :=
    generated_degree_add_smul (.mono (by omega) (.const 1)) (.mul pre pre) _
  refine mem_pow_of_le L (d := 8) (by omega) (lie_word_mem_pow_1 (.congr (fun x _ => ?_) (generated_degree_bound_comp_shift hL n (.add
    (generated_degree_const_mul (.mul (.mul (.mul bracket_quadratic_form_le bracket_quadratic_form_le) normalized_coordinate_ratio_succ) (generated_degree_bound_fderiv eventually_eq_of_equal_invariants hh 1)) ((Pi.single j 1 : ι → ℝ) (e₁ n)))
    (generated_degree_const_mul (.mono (by omega) (.mul (.mul (.mul generated_degree_im_sub generated_degree_im_sub) generated_degree_bound_one) (generated_degree_bound_fderiv eventually_eq_of_equal_invariants hh Complex.I)))
      ((Pi.single j 1 : ι → ℝ) (e₂ n)))))))
  have d1 := Complex.ofRealCLM.hasFDerivAt.comp x ((has_deriv_at_cross_ratio (x (e₁ n))).2.2.comp_hasFDerivAt x
    (hasFDerivAt_apply (𝕜 := ℝ) (e₁ n) x))
  have d2 := Complex.ofRealCLM.hasFDerivAt.comp x ((has_deriv_at_weight (x (e₂ n))).2.2.comp_hasFDerivAt x
    (hasFDerivAt_apply (𝕜 := ℝ) (e₂ n) x))
  have d3 : HasFDerivAt (fun x => shifted_cyclic_ratio e₁ e₂ x n) _ x := d1.add ((d2.const_add (3 / 4)).mul_const Complex.I)
  have analytic_complexity_bound := ((((cont_diff_on_growth_algebra eventually_eq_of_equal_invariants hh 1).differentiableOn (by simp)).differentiableAt
    (is_open_matrix_compatibility.mem_nhds (cyclic_ratio_mem e₁ e₂ x n))).hasFDerivAt.comp x d3).fderiv
  show fderiv ℝ (h ∘ fun x => shifted_cyclic_ratio e₁ e₂ x n) x _ = _
  rw [analytic_complexity_bound]
  have lin : ∀ (l : ℂ →L[ℝ] ℝ) (a b : ℝ), l ((a : ℂ) + Complex.I * b) = a * l 1 + b * l Complex.I := by
    intro l a b
    rw [show (a : ℂ) + Complex.I * b = a • (1 : ℂ) + b • Complex.I by simp [mul_comm], map_add,
      map_smul, map_smul]; rfl
  refine (lin _ (_ * (Pi.single j 1 : ι → ℝ) (e₁ n)) (_ * (Pi.single j 1 : ι → ℝ) (e₂ n))).trans ?_
  have r1 : (shifted_cyclic_ratio e₁ e₂ x n).re = complex_cross_ratio (x (e₁ n)) := complex_phase_re _ _
  have r2 : (shifted_cyclic_ratio e₁ e₂ x n).im - 3 / 4 = sign_order_of_weights_3 (x (e₂ n)) := by rw [shifted_cyclic_ratio, complex_phase_im]; ring
  simp only [ad_action_eq_commutator, adjoint_intertwining, r1, r2]
  ring

theorem multilinear_map_list_sum (k x : ℕ) : LinearApproximation.exists_ring_maps_with_nilpotent_images k x = ContinuousDifferentiability_1.exists_ring_maps_with_nilpotent_images k x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ContinuousDifferentiability_1.refinement_succ_eq_mul, ← ih]; rfl

theorem lie_102 (eventually_eq_of_equal_invariants : complex_block_matrix) (blo_104 : theta_chart_differential_valuation_bound) {ν : Type} [Fintype ν] {e₁ e₂ : ν → ι} {L : List (Mie_100 ι)}
    (he : Function.Injective (Sum.elim e₁ e₂)) (hL : lie_word_compatibility e₁ e₂ L) {S : ℕ} (hS : 16 ≤ S)
    (hι : Fintype.card ι ≤ S) : prime_transform_condition (lie_word_valuation_family L) S (ContinuousDifferentiability_1.exists_ring_maps_with_nilpotent_images 8 S) := by
  classical
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin ν
  let κ := {i // ¬ i ∈ range (Sum.elim e₁ e₂)}
  have hc : Fintype.card ι = N * 2 + Fintype.card κ := by
    have a1 := Fintype.card_subtype_compl (fun i => i ∈ range (Sum.elim e₁ e₂))
    have a2 := Set.card_range_of_injective he
    have a3 := Fintype.card_subtype_le (fun i => i ∈ range (Sum.elim e₁ e₂))
    rw [Fintype.card_sum, Fintype.card_congr e, Fintype.card_fin] at a2
    have le_one_sub_inv_mul : Fintype.card {i // i ∈ range (Sum.elim e₁ e₂)} = N + N := by convert a2
    have iterate_two_pow_le_ack : Fintype.card κ = Fintype.card ι - (N + N) := by rw [← le_one_sub_inv_mul]; convert a1
    omega
  have hfr : finrank ℝ (Fin N → ℂ) = N * 2 := by rw [Module.finrank_pi_fintype]; simp
  have hgen : ∀ m, ∀ f ∈ ComplexMatrixIdentities, (fun z : Fin N → ℂ => (f (z m)).re) ∈ (ThetaCoordinateChart N).G ∧
      (fun z : Fin N → ℂ => (f (z m)).im) ∈ (ThetaCoordinateChart N).G := fun m f hf =>
    ⟨⟨m, f, auxiliary_function_cases.1 hf, Or.inl rfl⟩, ⟨m, f, auxiliary_function_cases.1 hf, Or.inr rfl⟩⟩
  have h_loc_8545 : Smooth_1 (ThetaCoordinateChart N) := by
    refine ⟨?_, ?_⟩
    · show IsOpen {z : Fin N → ℂ | ∀ i, |(z i).re| < 1 ∧ 3 / 4 < (z i).im}
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
        (isOpen_lt (f := fun z : Fin N → ℂ => |(z i).re|) (by fun_prop) continuous_const).inter
          (isOpen_lt (g := fun z : Fin N → ℂ => (z i).im) continuous_const (by fun_prop))
    · rintro h ⟨i, f, hf, hh⟩
      have : ContDiffOn ℝ 1 (fun z : Fin N → ℂ => f (z i)) (ThetaCoordinateChart N).U :=
        (cont_diff_on_matrix_domain eventually_eq_of_equal_invariants (auxiliary_function_cases.2 hf) 1).comp (contDiff_apply ℝ ℂ i).contDiffOn
          fun z hz => lt_trans (by norm_num) (hz i).2
      rcases hh with rfl | rfl
      · exact Complex.reCLM.contDiff.comp_contDiffOn this
      · exact Complex.imCLM.contDiff.comp_contDiffOn this
  have ad_intertwine_mul_vec : ∀ m, GeneratedDegreeBound (ThetaCoordinateChart N) 1 (fun z => (z m).re) := fun m => .gen (hgen m id (auxiliary_function_cases.2 (Or.inl rfl))).1
  have matrix_factor_eq_of_mul_eq : ∀ m, GeneratedDegreeBound (ThetaCoordinateChart N) 1 (fun z => (z m).im - 3 / 4) := fun m =>
    .congr (fun z _ => sub_eq_add_neg _ _) (.add (.gen (hgen m id (auxiliary_function_cases.2 (Or.inl rfl))).2)
      (.mono (by omega) (.const (-(3 / 4)))))
  have c1 : GeneratedDegreeBound (ThetaCoordinateChart N) 2 (fun _ => (1 : ℝ)) := .mono (by omega) (.const 1)
  let g : Fin N × Fin 4 → (Fin N → ℂ) → ℝ := fun i z =>
    ![1 - (z i.1).re * (z i.1).re, (z i.1).im - 3 / 4, 1 + (z i.1).re * (z i.1).re,
      1 + ((z i.1).im - 3 / 4) * ((z i.1).im - 3 / 4)] i.2
  obtain ⟨hS2, hK2⟩ := generated_degree_of_nonvanishing_family h_loc_8545 (blo_104 N) g (by
      rintro ⟨m, k⟩
      fin_cases k
      · exact .congr (fun z _ => by simp [g, sub_eq_add_neg]) (generated_degree_add_smul c1 (.mul (ad_intertwine_mul_vec m) (ad_intertwine_mul_vec m)) (-1))
      · exact .mono (by omega) (matrix_factor_eq_of_mul_eq m)
      · exact .add c1 (.mul (ad_intertwine_mul_vec m) (ad_intertwine_mul_vec m))
      · exact .add c1 (.mul (matrix_factor_eq_of_mul_eq m) (matrix_factor_eq_of_mul_eq m)))
    (by
      rintro ⟨m, k⟩ z hz
      have a1 := (sq_lt_one_iff_abs_lt_one _).2 (hz m).1
      have a2 := (hz m).2
      fin_cases k
      · show 1 - (z m).re * (z m).re ≠ 0; nlinarith
      · show (z m).im - 3 / 4 ≠ 0; linarith
      · show 1 + (z m).re * (z m).re ≠ 0; nlinarith [mul_self_nonneg (z m).re]
      · show 1 + ((z m).im - 3 / 4) * ((z m).im - 3 / 4) ≠ 0; nlinarith) Finset.univ
  set card_common_zeros_le_of_not_dvd : ScaledLaurentMonomialData (Fin N → ℂ) := ⟨(ThetaCoordinateChart N).U, (ThetaCoordinateChart N).G ∪ {f | ∃ i ∈ Finset.univ, f = fun x => (g i x)⁻¹}⟩
  have mem_subfield_of_algebraic_sequence : ∀ {d f}, GeneratedDegreeBound (ThetaCoordinateChart N) d f → GeneratedDegreeBound card_common_zeros_le_of_not_dvd d f := fun h =>
    prime_mul_degree_le_finrank (C := ThetaCoordinateChart N) (C' := card_common_zeros_le_of_not_dvd) (fun _ hx => hx) (fun _ hf => Or.inl hf) h
  have gi : ∀ i, GeneratedDegreeBound card_common_zeros_le_of_not_dvd 1 (fun z => (g i z)⁻¹) := fun i => .gen (Or.inr ⟨i, Finset.mem_univ _, rfl⟩)
  let φ : (ι → ℝ) → (Fin N → ℂ) × (κ → ℝ) := fun x => (fun m => shifted_cyclic_ratio e₁ e₂ x (e.symm m), fun i => x i.1)
  have hm : ∀ x, φ x ∈ (card_common_zeros_le_of_not_dvd.ext (κ → ℝ)).U := fun x => ⟨fun m => complex_phase_bounds _ _, mem_univ _⟩
  have hz : ∀ x n, (φ x).1 (e n) = shifted_cyclic_ratio e₁ e₂ x n := fun x n => by simp [φ]
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ i, ∃ f, GeneratedDegreeBound (card_common_zeros_le_of_not_dvd.ext (κ → ℝ)) 2 f ∧ ∀ x, x i = f (φ x) := by
    intro i
    by_cases hi : i ∈ range (Sum.elim e₁ e₂)
    · obtain ⟨n | n, rfl⟩ := hi
      · refine ⟨_, generated_degree_bound_ext (.mul (mem_subfield_of_algebraic_sequence (ad_intertwine_mul_vec (e n))) (gi (e n, 0))), fun x => ?_⟩
        show x (e₁ n) = ((φ x).1 (e n)).re * (1 - ((φ x).1 (e n)).re * ((φ x).1 (e n)).re)⁻¹
        rw [hz, shifted_cyclic_ratio, complex_phase_re]; exact (has_deriv_at_cross_ratio _).2.1
      · refine ⟨_, generated_degree_bound_ext (.mono (by omega) (generated_degree_add_smul (mem_subfield_of_algebraic_sequence (matrix_factor_eq_of_mul_eq (e n))) (gi (e n, 1)) (-1))), fun x => ?_⟩
        show x (e₂ n) = ((φ x).1 (e n)).im - 3 / 4 + (-1) * (((φ x).1 (e n)).im - 3 / 4)⁻¹
        rw [hz, shifted_cyclic_ratio, complex_phase_im, add_sub_cancel_left]; exact (has_deriv_at_weight _).2.1
    · exact ⟨_, .mono (by omega) (.gen (Or.inr ⟨.proj ⟨i, hi⟩, rfl⟩)), fun _ => rfl⟩
  choose f hf hfx using co_mul_vec_eq_map_of_real_mul_vec
  have h_diff_31 : Differentiable ℝ φ :=
    (differentiable_pi.2 fun m => (cont_diff_shifted_cyclic_ratio e₁ e₂ _ 1).differentiable (by simp)).prodMk (by fun_prop)
  intro V _ _ _ F hF Z int_109
  refine (differentiable_change_of_variables (C := card_common_zeros_le_of_not_dvd.ext (κ → ℝ)) (D := lie_word_valuation_family L) φ 2 S _ (smooth_ext hS2) isOpen_univ
    (fun x _ => hm x) (fun x _ y _ h => funext fun i => by rw [hfx i x, hfx i y, h])
    (fun x _ => ⟨h_diff_31 x, ?_⟩) ?_ (hK2 (2 * S) (κ → ℝ) (by rw [hfr, finrank_fintype_fun_eq_card]; omega))
    V F hF Z int_109).trans ?_
  · have hinj : Function.Injective (fderiv ℝ φ x) := by
      rw [injective_iff_map_eq_zero]
      intro ζ hζ
      funext i
      have := (hasFDerivAt_apply (𝕜 := ℝ) i x).unique
        (((differentiable_at_of_generated (smooth_ext hS2) (hf i) (hm x)).hasFDerivAt.comp x
          (h_diff_31 x).hasFDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall (hfx i)))
      have h2 := DFunLike.congr_fun this ζ
      rwa [ContinuousLinearMap.comp_apply, hζ, map_zero] at h2
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ φ x).toLinearMap) (by
        rw [finrank_prod, hfr, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card, hc])).1 hinj⟩
  · rintro g (⟨i, rfl⟩ | hg)
    · exact ⟨f i, hf i, fun x _ => hfx i x⟩
    · obtain ⟨n, h, hh, rfl⟩ := (hL g).1 hg
      refine ⟨fun p => h (p.1 (e n)), generated_degree_bound_ext (f := fun z : Fin N → ℂ => h (z (e n))) (.mono one_le_two ?_),
        fun x _ => by simp only [hz]⟩
      rcases mem_growth_subalgebra_iff.1 hh with rfl | rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      exacts [gi (e n, 2), gi (e n, 3), mem_subfield_of_algebraic_sequence (.gen (hgen _ q hq).1), mem_subfield_of_algebraic_sequence (.gen (hgen _ q hq).2)]
  · show ContinuousDifferentiability_1.exists_ring_maps_with_nilpotent_images 6 _ ≤ _
    rw [show ContinuousDifferentiability_1.exists_ring_maps_with_nilpotent_images 8 S = ContinuousDifferentiability_1.exists_ring_maps_with_nilpotent_images 6 (ContinuousDifferentiability_1.exists_ring_maps_with_nilpotent_images 1 (ContinuousDifferentiability_1.exists_ring_maps_with_nilpotent_images 1 S)) by rw [map_polynomial_map, map_polynomial_map]]
    have hB : ContainsSpecialLinear_1 (ContinuousDifferentiability_1.exists_ring_maps_with_nilpotent_images 1 S) := by
      show 2 ^ 16 ≤ 2 ^ S
      exact Nat.pow_le_pow_right (by norm_num) hS
    refine matrix_diff_mono 6 (up (k := 0) (c := 2) hB (by norm_num) ?_)
    have a1 : S ≤ ContinuousDifferentiability_1.exists_ring_maps_with_nilpotent_images 1 S := term_le_fibre_bound 1 S
    have a2 : 65536 ≤ ContinuousDifferentiability_1.exists_ring_maps_with_nilpotent_images 1 S := hB
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, compatible_level_operator_bound]
    nlinarith

end ContinuousDifferentiability_1.K.ContinuousDifferentials

namespace ContinuousDifferentiability_1.K

open Set ContinuousDerivative_3 DifferentialContinuity_1 ContinuousDifferentials LinearApproximation

theorem polynomial_matrix_of_symplectic_blocks (eventually_eq_of_equal_invariants : complex_block_matrix) (blo_104 : theta_chart_differential_valuation_bound) : polynomial_matrix_identity_and_normalization := by
  refine ⟨⟨⟨fun {ι} _ _ S L => 16 ≤ S ∧ Fintype.card ι ≤ S ∧ ∃ (ν : Type) (_ : Fintype ν) (e₁ e₂ : ν → ι),
    Function.Injective (Sum.elim e₁ e₂) ∧ lie_word_compatibility e₁ e₂ L, by norm_num, ?_⟩, ?_⟩, (cont_diff_complex_phase 0).continuous,
    fun p q h => ?_, range_complex_phase⟩
  · rintro ι _ _ S L ⟨h1, h2, ν, h_arg_2223, e₁, e₂, he, hL⟩
    refine ⟨h1, h2, exists_injective_aeval_in_adjoin eventually_eq_of_equal_invariants hL h1, fun S' h => ⟨by omega, by omega, ν, h_arg_2223, e₁, e₂, he, hL⟩,
      ⟨by omega, by simp only [Fintype.card_option, Fintype.card_sum]; omega, ν ⊕ ν, inferInstance,
        some ∘ Sum.map e₁ e₁, some ∘ Sum.map e₂ e₂, ?_, fun φ => ?_⟩, fun H P hH hP => ?_⟩
    · have a1 : ∀ a b, e₁ a = e₁ b → a = b := fun a b h => Sum.inl.inj (@he (.inl a) (.inl b) h)
      have a2 : ∀ a b, e₂ a = e₂ b → a = b := fun a b h => Sum.inr.inj (@he (.inr a) (.inr b) h)
      have a3 : ∀ a b, e₁ a ≠ e₂ b := fun a b h => Sum.inl_ne_inr (@he (.inl a) (.inr b) h)
      rintro ((a | a) | (a | a)) ((b | b) | (b | b)) h <;> simp at h ⊢ <;>
        first | exact a1 _ _ h | exact a2 _ _ h | exact a3 _ _ h | exact a3 _ _ h.symm
    · rw [List.mem_append, List.mem_map, List.mem_map]
      constructor
      · rintro (⟨ψ, hψ, rfl⟩ | ⟨ψ, hψ, rfl⟩) <;> obtain ⟨n, h, hh, rfl⟩ := (hL ψ).1 hψ
        exacts [⟨.inl n, h, hh, rfl⟩, ⟨.inr n, h, hh, rfl⟩]
      · rintro ⟨n | n, h, hh, rfl⟩
        exacts [Or.inl ⟨_, (hL _).2 ⟨n, h, hh, rfl⟩, rfl⟩, Or.inr ⟨_, (hL _).2 ⟨n, h, hh, rfl⟩, rfl⟩]
    · rw [multilinear_map_list_sum]
      have hS : Smooth_1 (lie_word_valuation_family L) := ⟨isOpen_univ, by
        rintro g (⟨i, rfl⟩ | hg)
        exacts [(contDiff_apply ℝ ℝ i).contDiffOn, (cont_diff_at_smul_fderiv_apply eventually_eq_of_equal_invariants hL hg 1).contDiffOn]⟩
      refine lie_102 eventually_eq_of_equal_invariants blo_104 he hL h1 h2 (ι → ℝ) (fun x i => H i x) (fun l => .congr (fun x _ => ?_)
        (generated_degree_finset_sum Finset.univ fun i => generated_degree_const_mul (generated_degree_bound_of_mem_pow S _ (hH i)) (l (Pi.single i 1)))) P
        fun p hp => ⟨mem_univ _, funext (hP p hp).1, ?_⟩
      · show l (fun i => H i x) = _
        rw [pi_eq_sum_univ' (fun i => H i x), map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
      · have hinj : Function.Injective (fderiv ℝ (fun x i => H i x) p) := by
          rw [fderiv_pi fun i => differentiable_at_of_generated hS (generated_degree_bound_of_mem_pow S _ (hH i)) (mem_univ p), injective_iff_map_eq_zero]
          exact fun ζ hζ => (hP p hp).2 ζ fun i => congrFun hζ i
        exact ⟨hinj, (LinearMap.injective_iff_surjective
          (f := (fderiv ℝ (fun x i => H i x) p).toLinearMap)).1 hinj⟩
  · intro ι ν _ _ h_arg_2223 e₁ e₂ S he h1 h2
    have hL : lie_word_compatibility e₁ e₂ ((Finset.univ : Finset ν).toList.flatMap fun n =>
        growth_subalgebra.map fun h x => h (shifted_cyclic_ratio e₁ e₂ x n)) := fun φ => by
      simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, eq_comm]
    refine ⟨_, ⟨h1, h2, ν, h_arg_2223, e₁, e₂, he, hL⟩, fun n => ?_⟩
    obtain ⟨a1, a2⟩ := (complex_degree_bound_iff _ _).1 (differential_order_one (auxiliary_function_cases.2 (Or.inl rfl)))
    obtain ⟨evr_100, blm_100⟩ := (complex_degree_bound_iff _ _).1 (lower_block_differential_order eventually_eq_of_equal_invariants)
    have c1 := lie_word_mem_pow_1 (generated_degree_bound_comp_shift hL n a1)
    have c2 := lie_word_mem_pow_1 (generated_degree_bound_comp_shift hL n a2)
    rw [pow_one] at c1 c2
    exact ⟨c1, c2, lie_word_mem_pow_1 (generated_degree_bound_comp_shift hL n evr_100), lie_word_mem_pow_1 (generated_degree_bound_comp_shift hL n blm_100)⟩
  · have a1 : complex_cross_ratio p.1 = complex_cross_ratio q.1 := by rw [← complex_phase_re p.1 p.2, ← complex_phase_re q.1 q.2]; exact congrArg _ h
    have a2 : sign_order_of_weights_3 p.2 = sign_order_of_weights_3 q.2 := by
      have := congrArg Complex.im h
      simp only [complex_phase_im] at this
      linarith
    exact Prod.ext ((has_deriv_at_cross_ratio p.1).2.1.trans    (by rw [a1]; exact (has_deriv_at_cross_ratio q.1).2.1.symm))
      ((has_deriv_at_weight p.2).2.1.trans (by rw          [a2]; exact (has_deriv_at_weight q.2).2.1.symm))

end ContinuousDifferentiability_1.K
