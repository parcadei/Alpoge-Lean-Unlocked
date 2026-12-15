import P.SubstitutionOfIntegralPolynomialTests_M61363
import P.CoordinateMatrixTransform_M04318

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder
open w_arith.Hyperbolic_1.DifferentialIntegration.substitution_of_integral_polynomial_tests.FiniteMatrix_3

namespace w_arith.Hyperbolic_1.DifferentialIntegration.substitution_of_integral_polynomial_tests.ContinuousIntegral_1

open w_arith.Hyperbolic_1

variable {N R : ℕ}

private def paired_bounds_of_iterate_le (y : Space_1 N) : Fin N × Fin N → ℂ := fun p => y p.1 * star (y p.2)

private lemma continuous_paired_bounds : Continuous (paired_bounds_of_iterate_le (N := N)) := by
  unfold paired_bounds_of_iterate_le
  fun_prop

private lemma exists_unit_scalar_of_equal_pairings {y y' : Space_1 N} (hy : exists_bounded_radical_certificate y = 1) (hy' : exists_bounded_radical_certificate y' = 1)
    (h : paired_bounds_of_iterate_le y = paired_bounds_of_iterate_le y') : ∃ a : ℂ, ‖a‖ = 1 ∧ y' = a • y := by
  set a : ℂ := ∑ l, y' l * star (y l) with ha
  have hsq : ∀ v : Space_1 N, (∑ l, v l * star (v l)) = ((exists_bounded_radical_certificate v : ℝ) : ℂ) := by
    intro v
    simp only [exists_bounded_radical_certificate, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact Complex.mul_conj' _
  have h_loc_24278 : y' = a • y := by
    funext p
    have hp : ∀ l, y' l * star (y l) * y p = y' l * (y' p * star (y' l)) := by
      intro l
      have := congrFun h (p, l)
      simp only [paired_bounds_of_iterate_le] at this
      rw [← this]
      ring
    simp only [Pi.smul_apply, smul_eq_mul, ha, Finset.sum_mul, hp]
    have := hsq y'
    rw [hy', Complex.ofReal_one] at this
    calc y' p = y' p * ∑ l, y' l * star (y' l) := by rw [this, mul_one]
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  refine ⟨a, ?_, h_loc_24278⟩
  have hn : exists_bounded_radical_certificate y' = ‖a‖ ^ 2 * exists_bounded_radical_certificate y := by
    rw [h_loc_24278]
    simp only [exists_bounded_radical_certificate, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  rw [hy, hy', mul_one] at hn
  have h0 : 0 ≤ ‖a‖ := norm_nonneg a
  nlinarith [sq_nonneg (‖a‖ - 1), sq_nonneg (‖a‖ + 1)]

private lemma eval_conjugate_transpose (y : Space_1 N) (Q : MvPolynomial (Fin N × Fin N) ℂ) :
    MvPolynomial.eval (paired_bounds_of_iterate_le y) (MvPolynomial.rename Prod.swap (MvPolynomial.map (starRingEnd ℂ) Q)) =
      star (MvPolynomial.eval (paired_bounds_of_iterate_le y) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp_all
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.rename_X, MvPolynomial.eval_X, hp, star_mul]
    simp [paired_bounds_of_iterate_le, mul_comm]

private lemma exists_uniform_polynomial_approximation {K : Set (Fin N × Fin N → ℂ)} (hK : IsCompact K)
    (hKs : ∀ M ∈ K, ∀ p, star (M p) = M p.swap) (g : (Fin N × Fin N → ℂ) → ℂ) (hg : ContinuousOn g K)
    {ε : ℝ} (hε : 0 < ε) : ∃ P : MvPolynomial (Fin N × Fin N) ℂ, ∀ M ∈ K, ‖MvPolynomial.eval M P - g M‖ < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let coords : Fin N × Fin N → C(K, ℂ) := fun p => ⟨fun M => M.1 p, (continuous_apply p).comp continuous_subtype_val⟩
  have heval : ∀ (Q : MvPolynomial (Fin N × Fin N) ℂ) (M : K),
      MvPolynomial.aeval coords Q M = MvPolynomial.eval M.1 Q := by
    intro Q M
    induction Q using MvPolynomial.induction_on with
    | C a => simp [Algebra.algebraMap_eq_smul_one]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, coords]
  let A : StarSubalgebra ℂ C(K, ℂ) :=
    { (MvPolynomial.aeval coords).range with
      star_mem' := by
        rintro f ⟨Q, rfl⟩
        refine ⟨MvPolynomial.rename Prod.swap (MvPolynomial.map (starRingEnd ℂ) Q), ?_⟩
        ext M
        change MvPolynomial.aeval coords _ M = star (MvPolynomial.aeval coords Q M)
        rw [heval, heval]
        obtain ⟨M, hM⟩ := M
        have h_loc_189 : ∀ Q' : MvPolynomial (Fin N × Fin N) ℂ,
            MvPolynomial.eval M (MvPolynomial.rename Prod.swap (MvPolynomial.map (starRingEnd ℂ) Q')) =
              star (MvPolynomial.eval M Q') := by
          intro Q'
          induction Q' using MvPolynomial.induction_on with
          | C a => simp
          | add p q hp hq => simp_all
          | mul_X p i hp =>
            simp only [map_mul, MvPolynomial.map_X, MvPolynomial.rename_X, MvPolynomial.eval_X, hp, star_mul]
            rw [hKs M hM i, mul_comm]
        exact h_loc_189 Q }
  have hsep : A.SeparatesPoints := by
    intro M M' eva_108
    have : M.1 ≠ M'.1 := fun h => eva_108 (Subtype.ext h)
    obtain ⟨p, hp⟩ := Function.ne_iff.mp this
    refine ⟨coords p, ⟨coords p, ⟨MvPolynomial.X p, by simp⟩, rfl⟩, hp⟩
  have h_loc_17519 := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  let preserves_sum_symplectic_forms : C(K, ℂ) := ⟨K.domRestrict g, hg.domRestrict⟩
  have hmem : preserves_sum_symplectic_forms ∈ closure (A : Set C(K, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, h_loc_17519]
    trivial
  obtain ⟨b, h_loc_5200, hb⟩ := Metric.mem_closure_iff.mp hmem ε hε
  obtain ⟨Q, rfl⟩ := h_loc_5200
  refine ⟨Q, fun M hM => ?_⟩
  have h1 := ContinuousMap.dist_apply_le_dist (f := preserves_sum_symplectic_forms) (g := MvPolynomial.aeval coords Q) ⟨M, hM⟩
  rw [heval, dist_comm, dist_eq_norm] at h1
  exact lt_of_le_of_lt h1 hb

private lemma hermitian_convex_selection {S : Set (Space_1 N)} (hS : IsCompact S)
    (hS1 : ∀ y ∈ S, exists_bounded_radical_certificate y = 1) (G : Space_1 N → Matrix (Fin R) (Fin R) ℂ → Prop)
    (hconv : ∀ y ∈ S, Convex ℝ {c | c.IsHermitian ∧ G y c})
    (hloc : ∀ y ∈ S, ∀ c, G y c → ∀ᶠ y' in 𝓝 y, y' ∈ S → G y' c)
    (eva_108 : ∀ y ∈ S, ∃ c, c.IsHermitian ∧ G y c)
    (h_mem_363 : ∀ y ∈ S, ∀ c, G y c → ∀ a : ℂ, ‖a‖ = 1 → a • y ∈ S → G (a • y) c) :
    ∃ F : (Fin N × Fin N → ℂ) → Matrix (Fin R) (Fin R) ℂ, Continuous F ∧
      ∀ y ∈ S, (F (paired_bounds_of_iterate_le y)).IsHermitian ∧ G y (F (paired_bounds_of_iterate_le y)) := by
  classical
  choose! c0 h_arg_7754 h_arg_4714 using eva_108
  let V : Space_1 N → Set (Space_1 N) := fun y => {z | ∀ᶠ z' in 𝓝 z, z' ∈ S → G z' (c0 y)}
  have hVo : ∀ y, IsOpen (V y) := fun y => isOpen_setOfPred_eventually_nhds
  let O : S → Set (Fin N × Fin N → ℂ) := fun y => (paired_bounds_of_iterate_le '' (S \ V y))ᶜ
  have hOo : ∀ y, IsOpen (O y) := fun y =>
    ((hS.diff (hVo y)).image continuous_paired_bounds).isClosed.isOpen_compl
  have hlo_168 : ∀ (y : S), ∀ z ∈ S, paired_bounds_of_iterate_le z ∈ O y → G z (c0 y) := by
    intro y z hz h_mem_1253
    have hzV : z ∈ V y := by
      by_contra hn
      exact h_mem_1253 ⟨z, ⟨hz, hn⟩, rfl⟩
    exact hzV.self_of_nhds hz
  have hcover : paired_bounds_of_iterate_le '' S ⊆ ⋃ y : S, O y := by
    rintro _ ⟨z, hz, rfl⟩
    refine mem_iUnion.mpr ⟨⟨z, hz⟩, ?_⟩
    rintro ⟨w, ⟨hw, hwV⟩, hwz⟩
    obtain ⟨a, ha, rfl⟩ := exists_unit_scalar_of_equal_pairings (hS1 z hz) (hS1 w hw) hwz.symm
    exact hwV (hloc _ hw _ (h_mem_363 z hz _ (h_arg_4714 z hz) a ha hw))
  obtain ⟨t, ht⟩ := (hS.image continuous_paired_bounds).elim_finite_subcover O hOo hcover
  let ι : Fin t.card → S := fun k => (t.equivFin.symm k : S)
  have h_subset_26 : paired_bounds_of_iterate_le '' S ⊆ ⋃ k, O (ι k) := by
    intro M hM
    obtain ⟨y, field_condition_of_dehomogenization_1, h_mem_1530⟩ := mem_iUnion₂.mp (ht hM)
    exact mem_iUnion.mpr ⟨t.equivFin ⟨y, field_condition_of_dehomogenization_1⟩, by simpa [ι] using h_mem_1530⟩
  obtain ⟨f, h_lt_525, h_loc_16559, hf01, -⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact (fun k => hOo (ι k)) (hS.image continuous_paired_bounds) h_subset_26
  refine ⟨fun M => ∑ k, f k M • c0 (ι k), ?_, fun y hy => ?_⟩
  · exact continuous_finsetSum _ fun k _ => (f k).continuous.smul continuous_const
  · have hsum : ∑ k, f k (paired_bounds_of_iterate_le y) = 1 := by
      have := h_loc_16559 ⟨y, hy, rfl⟩
      simpa using this
    set T := Finset.univ.filter fun k => f k (paired_bounds_of_iterate_le y) ≠ 0
    have h1 : ∑ k ∈ T, f k (paired_bounds_of_iterate_le y) • c0 (ι k) = ∑ k, f k (paired_bounds_of_iterate_le y) • c0 (ι k) :=
      Finset.sum_filter_of_ne fun k _ hk h0 => hk (by rw [h0, zero_smul])
    have h2 : ∑ k ∈ T, f k (paired_bounds_of_iterate_le y) = 1 := by
      rw [Finset.sum_filter_ne_zero, hsum]
    have hmem := (hconv y hy).sum_mem (t := T) (fun k _ => (hf01 k _).1) h2 (fun k hk => by
      have hk' : f k (paired_bounds_of_iterate_le y) ≠ 0 := (Finset.mem_filter.mp hk).2
      have : paired_bounds_of_iterate_le y ∈ O (ι k) := h_lt_525 k (subset_tsupport _ hk')
      exact ⟨h_arg_7754 _ (ι k).2, hlo_168 (ι k) y hy this⟩)
    rw [h1] at hmem
    exact hmem

private lemma compact_open_matrix_approximation {S : Set (Space_1 N)} (hS : IsCompact S) (G : Space_1 N → Matrix (Fin R) (Fin R) ℂ → Prop)
    (hopen : ∀ y ∈ S, ∀ c, G y c → ∀ᶠ p in 𝓝 (y, c), p.1 ∈ S → G p.1 p.2)
    (F : Space_1 N → Matrix (Fin R) (Fin R) ℂ) (hF : Continuous F) (hFG : ∀ y ∈ S, G y (F y)) :
    ∃ ε > 0, ∀ y ∈ S, ∀ c : Matrix (Fin R) (Fin R) ℂ, (∀ i j, ‖c i j - F y i j‖ < ε) → G y c := by
  let W : Set (Space_1 N × (Fin R → Fin R → ℂ)) :=
    {q | ∀ᶠ q' in 𝓝 q, q'.1 ∈ S → G q'.1 (Matrix.of q'.2)}
  have h_loc_22970 : IsOpen W := isOpen_setOfPred_eventually_nhds
  let T : Set (Space_1 N × (Fin R → Fin R → ℂ)) := (fun y => (y, Matrix.of.symm (F y))) '' S
  have hT : IsCompact T := hS.image (continuous_id.prodMk hF)
  have h_loc_15266 : T ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    exact hopen y hy (F y) (hFG y hy)
  obtain ⟨ε, hε, h_le_3964⟩ := hT.exists_thickening_subset_open h_loc_22970 h_loc_15266
  refine ⟨ε, hε, fun y hy c hc => ?_⟩
  have hmem : ((y, Matrix.of.symm c) : Space_1 N × (Fin R → Fin R → ℂ)) ∈ thickening ε T := by
    refine mem_thickening_iff.mpr ⟨(y, Matrix.of.symm (F y)), ⟨y, hy, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    refine (dist_pi_lt_iff hε).mpr fun i => (dist_pi_lt_iff hε).mpr fun j => ?_
    rw [dist_eq_norm]
    exact hc i j
  exact (h_le_3964 hmem).self_of_nhds hy

theorem exists_hermitian_convex_selection {N R : ℕ} {S : Set (Space_1 N)} (hS : IsCompact S)
    (hS1 : ∀ y ∈ S, exists_bounded_radical_certificate y = 1) (G : Space_1 N → Matrix (Fin R) (Fin R) ℂ → Prop)
    (hconv : ∀ y ∈ S, Convex ℝ {c | c.IsHermitian ∧ G y c})
    (hopen : ∀ y ∈ S, ∀ c, G y c → ∀ᶠ p in 𝓝 (y, c), p.1 ∈ S → G p.1 p.2)
    (eva_108 : ∀ y ∈ S, ∃ c, c.IsHermitian ∧ G y c)
    (h_mem_363 : ∀ y ∈ S, ∀ c, G y c → ∀ a : ℂ, ‖a‖ = 1 → a • y ∈ S → G (a • y) c) :
    ∃ c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ, ∀ y ∈ S,
      (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j)).IsHermitian ∧
      G y (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j)) := by
  classical
  have hloc : ∀ y ∈ S, ∀ c, G y c → ∀ᶠ y' in 𝓝 y, y' ∈ S → G y' c := fun y hy c h =>
    ((continuous_id.prodMk continuous_const).tendsto y).eventually (hopen y hy c h)
  obtain ⟨F, hFc, hF⟩ := hermitian_convex_selection hS hS1 G hconv hloc eva_108 h_mem_363
  obtain ⟨ε, hε, h_arg_11887⟩ := compact_open_matrix_approximation hS G hopen (fun y => F (paired_bounds_of_iterate_le y)) (hFc.comp continuous_paired_bounds)
    fun y hy => (hF y hy).2
  have hKs : ∀ M ∈ paired_bounds_of_iterate_le '' S, ∀ p, star (M p) = M p.swap := by
    rintro _ ⟨y, -, rfl⟩ p
    simp [paired_bounds_of_iterate_le, mul_comm]
  have h_loc_466 : ∀ i j, ∃ P : MvPolynomial (Fin N × Fin N) ℂ, ∀ M ∈ paired_bounds_of_iterate_le '' S,
      ‖MvPolynomial.eval M P - F M i j‖ < ε := fun i j =>
    exists_uniform_polynomial_approximation (hS.image continuous_paired_bounds) hKs (fun M => F M i j)
      ((continuous_apply j).comp ((continuous_apply i).comp hFc)).continuousOn hε
  choose P hP using h_loc_466
  refine ⟨fun i j => (1 / 2 : ℂ) • (P i j + MvPolynomial.rename Prod.swap
    (MvPolynomial.map (starRingEnd ℂ) (P j i))), fun y hy => ?_⟩
  have hE : ∀ i j, MvPolynomial.eval (fun p => y p.1 * star (y p.2)) ((1 / 2 : ℂ) • (P i j +
      MvPolynomial.rename Prod.swap (MvPolynomial.map (starRingEnd ℂ) (P j i)))) =
      (1 / 2 : ℂ) * (MvPolynomial.eval (paired_bounds_of_iterate_le y) (P i j) + star (MvPolynomial.eval (paired_bounds_of_iterate_le y) (P j i))) := by
    intro i j
    change MvPolynomial.eval (paired_bounds_of_iterate_le y) _ = _
    simp only [MvPolynomial.smul_eval, map_add, eval_conjugate_transpose]
  have h_loc_577 := (hF y hy).1
  refine ⟨?_, h_arg_11887 y hy _ fun i j => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, hE, star_mul', star_add, star_star]
    simp only [one_div, star_inv₀, RCLike.star_def, map_ofNat]
    ring
  · simp only [Matrix.of_apply, hE]
    have h1 := hP i j (paired_bounds_of_iterate_le y) ⟨y, hy, rfl⟩
    have h2 := hP j i (paired_bounds_of_iterate_le y) ⟨y, hy, rfl⟩
    have h_loc_10875 : F (paired_bounds_of_iterate_le y) i j = (1 / 2 : ℂ) * (F (paired_bounds_of_iterate_le y) i j + star (F (paired_bounds_of_iterate_le y) j i)) := by
      rw [h_loc_577.apply i j]
      ring
    rw [h_loc_10875]
    have : (1 / 2 : ℂ) * (MvPolynomial.eval (paired_bounds_of_iterate_le y) (P i j) + star (MvPolynomial.eval (paired_bounds_of_iterate_le y) (P j i))) -
        (1 / 2 : ℂ) * (F (paired_bounds_of_iterate_le y) i j + star (F (paired_bounds_of_iterate_le y) j i)) =
        (1 / 2 : ℂ) * ((MvPolynomial.eval (paired_bounds_of_iterate_le y) (P i j) - F (paired_bounds_of_iterate_le y) i j) +
          star (MvPolynomial.eval (paired_bounds_of_iterate_le y) (P j i) - F (paired_bounds_of_iterate_le y) j i)) := by
      rw [star_sub]
      ring
    rw [this, norm_mul]
    calc ‖(1 / 2 : ℂ)‖ * ‖(MvPolynomial.eval (paired_bounds_of_iterate_le y) (P i j) - F (paired_bounds_of_iterate_le y) i j) +
          star (MvPolynomial.eval (paired_bounds_of_iterate_le y) (P j i) - F (paired_bounds_of_iterate_le y) j i)‖
        ≤ (1 / 2) * (‖MvPolynomial.eval (paired_bounds_of_iterate_le y) (P i j) - F (paired_bounds_of_iterate_le y) i j‖ +
          ‖MvPolynomial.eval (paired_bounds_of_iterate_le y) (P j i) - F (paired_bounds_of_iterate_le y) j i‖) := by
          rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
          gcongr
          exact (norm_add_le _ _).trans (by rw [norm_star])
      _ < (1 / 2) * (ε + ε) := by gcongr
      _ = ε := by ring

end w_arith.Hyperbolic_1.DifferentialIntegration.substitution_of_integral_polynomial_tests.ContinuousIntegral_1
