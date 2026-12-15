import P.PadicComplexValuation_M31693

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue
open MvPolynomial Finset Filter Topology
open scoped Classical
variable {s a a' m m' r r' d d' R R' : ℕ} {ζ : V s} {ρ ρ' : ℝ} {ι : Type}

theorem is_open_matrix_comparison : IsOpen (BoundedMatrixComparison ρ a) := by
  rw [BoundedMatrixComparison, Set.setOf_forall]
  exact isOpen_iInter_of_finite fun j => (isOpen_ne_fun (continuous_apply j) continuous_const).inter (isOpen_lt (continuous_apply j).norm continuous_const)
theorem punctured_disk_preconnected (ρ : ℝ) : IsPreconnected {z : ℂ | z ≠ 0 ∧ ‖z‖ < ρ} := by
  obtain h | h := le_or_gt ρ 0
  · exact Set.Subsingleton.isPreconnected fun z q => ((norm_nonneg z).trans_lt (q.2.trans_le h)).false.elim
  convert (convex_halfSpace_re_lt (Real.log ρ)).isPreconnected.image Complex.exp Complex.continuous_exp.continuousOn using 1
  ext z
  refine ⟨fun q => ⟨_, ?_, Complex.exp_log q.1⟩, ?_⟩
  · exact (Complex.log_re z).trans_lt (Real.log_lt_log (norm_pos_iff.2 q.1) q.2)
  · rintro ⟨w, q, rfl⟩; exact ⟨Complex.exp_ne_zero w, (Complex.norm_exp w).trans_lt ((Real.lt_log_iff_exp_lt h).1 q)⟩
theorem is_preconnected_matrix_comparison : IsPreconnected (BoundedMatrixComparison ρ a) := by
  convert isPreconnected_univ_pi fun _ : Fin a => punctured_disk_preconnected ρ using 1
  ext x; simp [BoundedMatrixComparison]
theorem bounded_matrix_comparison_mono_1 (h : ρ ≤ ρ') : BoundedMatrixComparison ρ a ⊆ BoundedMatrixComparison ρ' a := fun _ q j => ⟨(q j).1, (q j).2.trans_le h⟩
theorem generated_algebra_subset_bounded_comparison (h : 1 < ρ) : GeneratedFunctionAlgebra a ⊆ BoundedMatrixComparison ρ a := fun _ q j => ⟨(q j).1, (q j).2.trans_lt h⟩
theorem tail_mem_punctured_polydisc {x : V (a + 1)} (h : x ∈ BoundedMatrixComparison ρ (a + 1)) : Fin.tail x ∈ BoundedMatrixComparison ρ a := fun j => h j.succ
theorem update_mem_punctured_polydisc {x : V a} (h : x ∈ BoundedMatrixComparison ρ a) (j : Fin a) {z : ℂ} (p : z ≠ 0) (q : ‖z‖ < ρ) : Function.update x j z ∈ BoundedMatrixComparison ρ a := fun l => by
  by_cases c : l = j
  exacts [by subst c; simpa using ⟨p, q⟩, by simpa [c] using h l]
theorem is_open_weighted_columns {η : ℝ} : IsOpen (WeightedColumnData η a) := by
  rw [WeightedColumnData, Set.setOf_forall]; exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (by fun_prop)
theorem analytic_at_coordinate_update (x : V a) (j : Fin a) (z : ℂ) : AnalyticAt ℂ (Function.update x j) z := analyticAt_pi_iff.2 fun l => by
  by_cases c : l = j
  exacts [by subst c; simp only [Function.update_self]; exact analyticAt_id, by simp only [Function.update_of_ne c]; exact analyticAt_const]
theorem analytic_vanishing_of_mul_eq_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} (o : IsOpen U) (c : IsPreconnected U) {f g : E → ℂ} {x : E}
    (p : x ∈ U) (hf : ContinuousAt f x) (z : f x ≠ 0) (hg : AnalyticOnNhd ℂ g U) (e : ∀ y ∈ U, f y * g y = 0) : ∀ y ∈ U, g y = 0 :=
  hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero c p (by
    filter_upwards [hf.eventually_ne z, o.mem_nhds p] with y n q using (mul_eq_zero.1 (e y q)).resolve_left n)
theorem eq_zero_of_inverse_eval [Fintype ι] {Q : MvPolynomial ι ℂ} {x : ι → ℂ} (h : ∀ᶠ y in 𝓝 x, eval y Q = 0) : Q = 0 := MvPolynomial.funext fun y => by
  rw [map_zero]
  exact (AnalyticOnNhd.eval_mvPolynomial Q).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial h (Set.mem_univ y)
theorem analytic_at_mv_polynomial_eval_of_coords {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ι → ℂ} {x : E} (h : ∀ i, AnalyticAt ℂ (f · i) x)
    (P : MvPolynomial ι ℂ) : AnalyticAt ℂ (fun y => eval (f y) P) x := .aeval_mvPolynomial h P
theorem partial_derivative_total_degree_lt (P : MvPolynomial ι ℂ) (i : ι) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun w c => ?_
  rw [pderiv_monomial]
  exact (totalDegree_monomial_le _ _).trans ((Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) fun _ _ => rfl).trans (le_totalDegree c))
theorem has_fderiv_at_polynomial_eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι] {f : E → ι → ℂ} {x : E} {f' : ι → E →L[ℂ] ℂ}
    (h : ∀ i, HasFDerivAt (f · i) (f' i) x) (P : MvPolynomial ι ℂ) :
    HasFDerivAt (fun y => eval (f y) P) (∑ i, eval (f x) (pderiv i P) • f' i) x := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hasFDerivAt_const c x
  | add P Q p q => simp only [map_add, add_smul, sum_add_distrib]; exact p.add q
  | mul_X P i p =>
    simp only [map_mul, eval_X, pderiv_mul, map_add, add_smul, sum_add_distrib]
    convert p.mul (h i) using 1
    rw [add_comm, smul_sum, sum_eq_single i (fun l _ n => by simp [pderiv_X_of_ne n.symm]) (by simp)]
    simp [mul_comm _ (f x i), mul_smul]

namespace PadicComplexValuation
variable {S S' : Set (V a)} {f : V a → V m} {g g' : V a → ℂ}
theorem mono (h : PadicComplexValuation d S f g) (l : d ≤ d') : PadicComplexValuation d' S f g := h.imp fun _ h => ⟨h.1.trans l, h.2⟩
theorem valuation_condition_subset (h : PadicComplexValuation d S f g) (l : S' ⊆ S) : PadicComplexValuation d S' f g := h.imp fun _ h => ⟨h.1, fun x q => h.2 x (l q)⟩
theorem congr (h : PadicComplexValuation d S f g) (e : ∀ x ∈ S, g' x = g x) : PadicComplexValuation d S f g' := h.imp fun _ h => ⟨h.1, fun x q => (e x q).trans (h.2 x q)⟩
theorem pull (h : PadicComplexValuation d S f g) {T : Set (V a')} {ψ : V a' → V a} (l : Set.MapsTo ψ T S) : PadicComplexValuation d T (fun x => f (ψ x)) fun x => g (ψ x) :=
  h.imp fun _ h => ⟨h.1, fun _ q => h.2 _ (l q)⟩
theorem const (c : ℂ) : PadicComplexValuation d S f fun _ => c := ⟨C c, by simp, by simp⟩
theorem exists_complex_lattice_realization (i : Fin m) : PadicComplexValuation 1 S f (f · i) := ⟨X i, by simp, by simp⟩
theorem weight_parity_of_finite_steps (h : ∃ i, ∀ x ∈ S, g x = f x i) : PadicComplexValuation 1 S f g := h.elim fun i e => (exists_complex_lattice_realization i).congr e
theorem add (h : PadicComplexValuation d S f g) (h' : PadicComplexValuation d S f g') : PadicComplexValuation d S f fun x => g x + g' x := by
  obtain ⟨P, p, e⟩ := h; obtain ⟨Q, q, e'⟩ := h'
  exact ⟨P + Q, (totalDegree_add _ _).trans (max_le p q), fun x c => by rw [map_add, ← e x c, ← e' x c]⟩
theorem mul (h : PadicComplexValuation d S f g) (h' : PadicComplexValuation d' S f g') : PadicComplexValuation (d + d') S f fun x => g x * g' x := by
  obtain ⟨P, p, e⟩ := h; obtain ⟨Q, q, e'⟩ := h'
  exact ⟨P * Q, (totalDegree_mul _ _).trans (add_le_add p q), fun x c => by rw [map_mul, ← e x c, ← e' x c]⟩
theorem coeff_mul_sub_extremes_mem (c : ℂ) (h : PadicComplexValuation d S f g) : PadicComplexValuation d S f fun x => c * g x := ((const (d := 0) c).mul h).mono (zero_add d).le
theorem exi_106 (h : PadicComplexValuation d S f g) : PadicComplexValuation d S f fun x => -g x := (h.coeff_mul_sub_extremes_mem (-1)).congr fun _ _ => neg_eq_neg_one_mul _
theorem fg_adjoin_and_is_transcendence_basis (h : PadicComplexValuation d S f g) (h' : PadicComplexValuation d S f g') : PadicComplexValuation d S f fun x => g x - g' x := (h.add h'.exi_106).congr fun _ _ => sub_eq_add_neg _ _
theorem pow (h : PadicComplexValuation d S f g) (n : ℕ) : PadicComplexValuation (n * d) S f fun x => g x ^ n := by
  obtain ⟨P, p, e⟩ := h
  exact ⟨P ^ n, (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ p), fun x c => by rw [map_pow, ← e x c]⟩
theorem pol_100 {u : ι → V a → ℂ} (T : Finset ι) (h : ∀ i ∈ T, PadicComplexValuation d S f (u i)) : PadicComplexValuation d S f fun x => ∑ i ∈ T, u i x := by
  choose! P p e using h
  exact ⟨∑ i ∈ T, P i, totalDegree_finsetSum_le p, fun x c => by rw [map_sum]; exact sum_congr rfl fun i q => e i q x c⟩
theorem witt_filtration_finset_prod {d : ι → ℕ} {u : ι → V a → ℂ} (T : Finset ι) (h : ∀ i ∈ T, PadicComplexValuation (d i) S f (u i)) : PadicComplexValuation (∑ i ∈ T, d i) S f fun x => ∏ i ∈ T, u i x := by
  choose! P p e using h
  exact ⟨∏ i ∈ T, P i, (totalDegree_finsetProd _ _).trans (sum_le_sum p), fun x c => by rw [map_prod]; exact prod_congr rfl fun i q => e i q x c⟩
theorem flat_step_of_bounded_projectors {u : V a → ι → ℂ} {P : MvPolynomial ι ℂ} (p : P.totalDegree ≤ d) (h : ∀ i, PadicComplexValuation d' S f (u · i)) : PadicComplexValuation (d * d') S f fun x => eval (u x) P :=
  (pol_100 P.support fun w c => ((witt_filtration_finset_prod w.support fun i _ => (h i).pow (w i)).coeff_mul_sub_extremes_mem (P.coeff w)).mono (by
    rw [← sum_mul]; exact Nat.mul_le_mul_right _ ((le_totalDegree c).trans p))).congr fun x _ => eval_eq _ _
theorem comp {f' : V a → V m'} (h : PadicComplexValuation d S f g) (h' : ∀ i, PadicComplexValuation d' S f' (f · i)) : PadicComplexValuation (d * d') S f' g :=
  h.elim fun _ p => (flat_step_of_bounded_projectors p.1 h').congr p.2
theorem ext {f' : V a → V m'} (h : PadicComplexValuation d S f g) (h' : ∀ i, ∃ l, ∀ x ∈ S, f x i = f' x l) : PadicComplexValuation d S f' g :=
  (h.comp fun i => weight_parity_of_finite_steps (h' i)).mono (mul_one d).le
theorem map_pow_and_aeval_of_map_mul_right (h : PadicComplexValuation d S f g) {p : Polynomial ℂ} (l : p.natDegree ≤ d') : PadicComplexValuation (d' * d) S f fun x => p.eval (g x) :=
  (pol_100 (range (p.natDegree + 1)) fun i c => ((h.pow i).coeff_mul_sub_extremes_mem (p.coeff i)).mono
    (Nat.mul_le_mul_right _ ((Nat.lt_succ_iff.1 (mem_range.1 c)).trans l))).congr fun _ _ => Polynomial.eval_eq_sum_range _
theorem valuation_matrix_mul {l n k : Type} [Fintype n] {P : V a → Matrix l n ℂ} {Q : V a → Matrix n k ℂ} (p : ∀ i j, PadicComplexValuation d S f (P · i j))
    (q : ∀ i j, PadicComplexValuation d' S f (Q · i j)) (i : l) (j : k) : PadicComplexValuation (d + d') S f fun x => (P x * Q x) i j := pol_100 _ fun t _ => (p i t).mul (q t j)
theorem ana_103 (o : IsOpen S) (n : AnalyticOnNhd ℂ f S) (h : PadicComplexValuation d S f g) : AnalyticOnNhd ℂ g S := h.elim fun P p =>
  AnalyticOnNhd.congr o (fun x c => analytic_at_mv_polynomial_eval_of_coords (analyticAt_pi_iff.1 (n x c)) P) fun x c => (p.2 x c).symm
theorem aev_100 (o : IsOpen S) (n : GeometricallyPrimeLinearPresentation R S f) (h : PadicComplexValuation d S f g) (j : Fin a) : PadicComplexValuation (d + R) S f fun x => fderiv ℂ g x (Pi.single j 1) := by
  obtain ⟨P, p, e⟩ := h
  refine (pol_100 univ fun i _ => mul ⟨pderiv i P, (partial_derivative_total_degree_lt P i).trans p, fun _ _ => rfl⟩ (n.2 i j)).congr fun x c => ?_
  rw [EventuallyEq.fderiv_eq (eventually_of_mem (o.mem_nhds c) e),
    (has_fderiv_at_polynomial_eval (hasFDerivAt_pi'.1 (n.1 x c).differentiableAt.hasFDerivAt) P).fderiv]
  simp
end PadicComplexValuation
theorem fderiv_apply_coordinate_1 {f : V a → V m} {x : V a} (h : DifferentiableAt ℂ f x) (v : V a) (i : Fin m) : fderiv ℂ f x v i = fderiv ℂ (f · i) x v := by
  rw [(hasFDerivAt_pi'.1 h.hasFDerivAt i).fderiv]; rfl
theorem GeometricallyPrimeLinearPresentation.reindex_bounded_family {S : Set (V a)} {f : V a → V m} (h : ∀ i, AnalyticOnNhd ℂ (f · i) S ∧ ∀ j, PadicComplexValuation R S f fun x => fderiv ℂ (f · i) x (Pi.single j 1)) : GeometricallyPrimeLinearPresentation R S f :=
  have n : AnalyticOnNhd ℂ f S := analyticOnNhd_pi_iff.2 fun i => (h i).1
  ⟨n, fun i j => ((h i).2 j).congr fun x c => fderiv_apply_coordinate_1 (n x c).differentiableAt _ _⟩
theorem GeometricallyPrimeLinearPresentation.mono {S S' : Set (V a)} {f : V a → V m} (h : GeometricallyPrimeLinearPresentation R S f) (l : R ≤ R') (u : S' ⊆ S) : GeometricallyPrimeLinearPresentation R' S' f :=
  ⟨h.1.mono u, fun i j => ((h.2 i j).mono l).valuation_condition_subset u⟩
theorem characters_agree_on_domain.mono {S S' : Set (V a)} {g g' : V a → ℂ} (h : characters_agree_on_domain ζ R S g) (l : R ≤ R') (u : S' ⊆ S) (e : ∀ x ∈ S', g' x = g x) : characters_agree_on_domain ζ R' S' g' :=
  h.imp fun _ h => ⟨h.1.imp fun _ h => ⟨⟨h.1.1.trans l, fun m => (h.1.2 m).trans (Nat.cast_le.2 l)⟩, h.2⟩, h.2.1, fun x c => by
    rw [e x c]; exact h.2.2 x (u c)⟩

variable {φ : V a → V r}
theorem MinimalPole.ana_103 (h : MinimalPole ζ R ρ φ) : AnalyticOnNhd ℂ φ (BoundedMatrixComparison ρ a) := by
  obtain ⟨-, -, m, -, f, n, -, e⟩ := h
  exact analyticOnNhd_pi_iff.2 fun k => (PadicComplexValuation.weight_parity_of_finite_steps (e k)).ana_103 is_open_matrix_comparison n.1
theorem MinimalPole.integral_projection_criterion (h : MinimalPole ζ R ρ φ) (k : Fin r) : characters_agree_on_domain ζ R (BoundedMatrixComparison ρ a) (φ · k) := by
  obtain ⟨-, -, m, -, f, -, g, e⟩ := h
  exact (e k).elim fun i e => (g i).mono le_rfl subset_rfl e
theorem MinimalPole.mono (h : MinimalPole ζ R ρ φ) (l : R ≤ R') (u : ρ' ≤ ρ) : MinimalPole ζ R' ρ' φ := by
  obtain ⟨p, q, m, b, f, n, g, e⟩ := h
  exact ⟨p.trans l, q.trans l, m, b.trans l, f, n.mono l (bounded_matrix_comparison_mono_1 u), fun i => (g i).mono l (bounded_matrix_comparison_mono_1 u) fun _ _ => rfl,
    fun k => (e k).imp fun i e x c => e x (bounded_matrix_comparison_mono_1 u c)⟩
theorem MinimalPole.chain_of_injective_reindexing (h : MinimalPole ζ R ρ φ) {φ' : V a → V r'} (l : r' ≤ R) (u : ∀ k, ∃ k', ∀ x ∈ BoundedMatrixComparison ρ a, φ' x k = φ x k') : MinimalPole ζ R ρ φ' := by
  obtain ⟨p, -, m, b, f, n, g, e⟩ := h
  exact ⟨p, l, m, b, f, n, g, fun k => (u k).elim fun k' u => (e k').imp fun i e x c => (u x c).trans (e x c)⟩
theorem MinimalPole.congr (h : MinimalPole ζ R ρ φ) {φ' : V a → V r} (u : ∀ x ∈ BoundedMatrixComparison ρ a, φ' x = φ x) : MinimalPole ζ R ρ φ' :=
  h.chain_of_injective_reindexing h.2.1 fun k => ⟨k, fun x c => congrFun (u x c) k⟩
theorem MinimalPole.chart_comparison_of_graded_generators {φ : V a → V (r + 1)} (h : MinimalPole ζ R ρ φ) : MinimalPole ζ R ρ fun x => Fin.tail (φ x) :=
  h.chain_of_injective_reindexing (le_self_add.trans h.2.1) fun k => ⟨k.succ, fun _ _ => rfl⟩
theorem OppositeUnipotentFactorization.mono (h : OppositeUnipotentFactorization ζ R ρ φ) (l : R ≤ R') (u : ρ' ≤ ρ) : OppositeUnipotentFactorization ζ R' ρ' φ := ⟨h.1.mono l u, fun x c => h.2 x (bounded_matrix_comparison_mono_1 u c)⟩
theorem OppositeUnipotentFactorization.comp {R₁ R₂ : ℕ} {ψ : V a' → V a} (h : OppositeUnipotentFactorization ζ R₁ ρ φ) (h' : OppositeUnipotentFactorization ζ R₂ ρ' ψ) (u : Set.MapsTo ψ (BoundedMatrixComparison ρ' a') (BoundedMatrixComparison ρ a))
    (l : MinimalPole ζ R ρ' (φ ∘ ψ)) : OppositeUnipotentFactorization ζ R ρ' (φ ∘ ψ) := ⟨l, fun x c => by
  rw [fderiv_comp x (h.1.ana_103 _ (u c)).differentiableAt (h'.1.ana_103 x c).differentiableAt]
  exact (h.2 _ (u c)).comp (h'.2 x c)⟩
theorem coordinate_condition_iff_derivative_injective {x : V a} (h : DifferentiableAt ℂ φ x) : Function.Injective (fderiv ℂ φ x) ↔ ∀ v, (∀ k, fderiv ℂ (φ · k) x v = 0) → v = 0 := by
  rw [injective_iff_map_eq_zero]
  exact forall_congr' fun v => imp_congr_left (by simp only [funext_iff, fderiv_apply_coordinate_1 h, Pi.zero_apply])

variable {S S' : Set (V r)} {Q Q' : ∀ a, (V a → V r) → Prop}
theorem AuxiliaryPolynomialBounds.reindex_bounded_family [Fintype ι] (a : ι → ℕ) (φ : ∀ i, V (a i) → V r) (n : Fintype.card ι ≤ R)
    (h : ∀ p ∈ S, ∃ i, (OppositeUnipotentFactorization ζ R 1000 (φ i) ∧ Q _ (φ i)) ∧ ∃ x ∈ GeneratedFunctionAlgebra (a i), φ i x = p) : AuxiliaryPolynomialBounds ζ R S Q := by
  let e := (Fintype.equivFin {i // OppositeUnipotentFactorization ζ R 1000 (φ i) ∧ Q _ (φ i)}).symm
  refine ⟨_, (Fintype.card_subtype_le _).trans n, fun i => a (e i), fun i => φ (e i), fun i => (e i).2, fun p c => ?_⟩
  obtain ⟨i, q, z⟩ := h p c
  obtain ⟨j, u⟩ := e.surjective ⟨i, q⟩
  obtain rfl : (e j).1 = i := congrArg Subtype.val u
  exact ⟨j, z⟩
theorem AuxiliaryPolynomialBounds.push (h : AuxiliaryPolynomialBounds ζ R S Q) (l : R ≤ R') (u : S' ⊆ S) (Φ : V r → V r') {Q' : ∀ a, (V a → V r') → Prop}
    (g : ∀ a (ψ : V a → V r), OppositeUnipotentFactorization ζ R 1000 ψ → Q a ψ → ∀ x ∈ GeneratedFunctionAlgebra a, ψ x ∈ S' → OppositeUnipotentFactorization ζ R' 1000 (Φ ∘ ψ) ∧ Q' a (Φ ∘ ψ)) : AuxiliaryPolynomialBounds ζ R' (Φ '' S') Q' := by
  obtain ⟨N, n, a, ψ, c, v⟩ := h
  refine .reindex_bounded_family a (fun i => Φ ∘ ψ i) (by simpa using n.trans l) ?_
  rintro _ ⟨p, q, rfl⟩
  obtain ⟨i, x, y, rfl⟩ := v p (u q)
  exact ⟨i, g _ _ (c i).1 (c i).2 x y q, x, y, rfl⟩
theorem AuxiliaryPolynomialBounds.mono (h : AuxiliaryPolynomialBounds ζ R S Q) (l : R ≤ R') (u : S' ⊆ S) (g : ∀ a ψ, OppositeUnipotentFactorization ζ R 1000 ψ → Q a ψ → Q' a ψ := by exact fun _ _ _ => id) :
    AuxiliaryPolynomialBounds ζ R' S' Q' := by
  simpa using h.push l u id fun a ψ c q _ _ _ => ⟨c.mono l le_rfl, g a ψ c q⟩
theorem AuxiliaryPolynomialBounds.auxiliary_bounds_of_cover [Fintype ι] {T : ι → Set (V r)} (h : ∀ i, AuxiliaryPolynomialBounds ζ R (T i) Q) (l : R ≤ R') (n : Fintype.card ι * R ≤ R')
    (u : ∀ p ∈ S, ∃ i, p ∈ T i) : AuxiliaryPolynomialBounds ζ R' S Q := by
  choose N b a ψ c v using h
  refine .reindex_bounded_family (ι := Σ i, Fin (N i)) (fun t => a t.1 t.2) (fun t => ψ t.1 t.2) (by
    rw [Fintype.card_sigma]; exact (sum_le_card_nsmul _ _ R fun i _ => by simpa using b i).trans n) fun p q => ?_
  obtain ⟨i, q⟩ := u p q
  obtain ⟨j, z⟩ := v i p q
  exact ⟨⟨i, j⟩, ⟨(c i j).1.mono l le_rfl, (c i j).2⟩, z⟩
theorem AuxiliaryPolynomialBounds.homogeneous_ideal_linear_specialization (h : AuxiliaryPolynomialBounds ζ R S Q) (h' : AuxiliaryPolynomialBounds ζ R S' Q) (n : 2 * R ≤ R') : AuxiliaryPolynomialBounds ζ R' (S ∪ S') Q :=
  .auxiliary_bounds_of_cover (T := fun b : Bool => cond b S S') (fun b => by cases b <;> assumption) (by omega) n fun _ q => q.elim (⟨true, ·⟩) (⟨false, ·⟩)
theorem AuxiliaryPolynomialBounds.is_homogeneous_bind_bihomogeneous {R₁ : ℕ} (h : AuxiliaryPolynomialBounds ζ R S Q) (π : V r' → V r) {T : Set (V r')} {Q' : ∀ a, (V a → V r') → Prop} (u : Set.MapsTo π T S)
    (g : ∀ a (ψ : V a → V r), OppositeUnipotentFactorization ζ R 1000 ψ → Q a ψ → AuxiliaryPolynomialBounds ζ R₁ (T ∩ π ⁻¹' (ψ '' GeneratedFunctionAlgebra a)) Q') (l : R₁ ≤ R') (n : R * R₁ ≤ R') : AuxiliaryPolynomialBounds ζ R' T Q' := by
  obtain ⟨N, b, a, ψ, c, v⟩ := h
  exact .auxiliary_bounds_of_cover (fun i => g _ _ (c i).1 (c i).2) l ((Nat.mul_le_mul_right _ (by simpa using b)).trans n) fun p q =>
    (v _ (u q)).imp fun _ z => ⟨q, z⟩
theorem AuxiliaryPolynomialBounds.tendsto_of_flat_valuation_transfer {φ : V a → V r} (c : OppositeUnipotentFactorization ζ R 1000 φ) (q : Q a φ) (n : 1 ≤ R) : AuxiliaryPolynomialBounds ζ R (φ '' GeneratedFunctionAlgebra a) Q :=
  .reindex_bounded_family (ι := Unit) (fun _ => a) (fun _ => φ) n fun _ z => ⟨(), ⟨c, q⟩, z⟩

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue
