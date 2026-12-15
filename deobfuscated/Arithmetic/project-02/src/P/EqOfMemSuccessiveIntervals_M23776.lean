import P.ModelLiftingPrinciples_M96740

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace.PolynomialContinuity_2
open _root_.w_arith.PolynomialLinearAlgebra_1.Order _root_.w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds Complex

variable {k d : ℕ}

private theorem eq_of_mem_successive_intervals {a : ℕ → ℝ} (ha : StrictMono a) {m n : ℕ} {x : ℝ}
    (hm : x ∈ Ioo (a m) (a (m + 1))) (hn : x ∈ Ioo (a n) (a (n + 1))) : m = n := by
  by_contra eva_108
  rcases lt_or_gt_of_ne eva_108 with h | h
  · have : a (m + 1) ≤ a n := ha.monotone (by omega)
    linarith [hm.2, hn.1]
  · have : a (n + 1) ≤ a m := ha.monotone (by omega)
    linarith [hm.1, hn.2]

private theorem exists_linear_factorization_of_monic {n : ℕ} {p : ℂ[X]} (h_monic_17 : p.Monic) (exists_weighted_homogeneous_monic_relation : p.natDegree = n) :
    ∃ y : Fin n → ℂ, p = ∏ i, (X - C (y i)) := by
  have hcard : p.roots.toList.length = n := by
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, exists_weighted_homogeneous_monic_relation]
  refine ⟨fun i => p.roots.toList[(i : ℕ)]'(by rw [hcard]; exact i.2), ?_⟩
  have h1 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq h_monic_17
    IsAlgClosed.card_roots_eq_natDegree
  conv_lhs => rw [← h1, ← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe,
    ← Fin.prod_univ_getElem]
  rw [← Fin.prod_congr' _ (by simp [hcard] : n = _)]
  simp [List.getElem_map]

private theorem root_of_prod_linear_factors {n : ℕ} {y : Fin n → ℂ} {z : ℂ}
    (hz : (∏ i, (X - C (y i))).IsRoot z) : ∃ j, z = y j := by
  rw [IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨j, -, hj⟩ := hz
  exact ⟨j, by simpa [sub_eq_zero] using hj⟩

theorem eventually_im_lt_of_analytic_family (analytic_continuity_eq_1 : analytic_differentiation_condition) (Q : NormalLevelSubgroup k (d + 2)) (u : ℂ → GaloisEquivariantPlaneData k (d + 2)) (L : ℕ)
    (a : ℕ → ℝ) (β : ℕ → ℂ) (t : ℕ) (hu : ContinuousAt u 0) (h_loc_11894 : ValuedChartConditions (u 0) L a β) (h' : ℝ)
    (hh' : (β t).im < h') :
    ∀ᶠ s in 𝓝 (0 : ℂ), ∀ (w : Num_100 k (d + 2)) col, w.1 = u s → prime_window_condition_2 Q.R w L a col →
      Q.R.at w {T | T.re ∈ Ioo (a t) (a (t + 1)) ∧ T.im < h'} = {i | col i = t} := by
  have ha := h_loc_11894.1
  obtain ⟨h_monic_17, exists_weighted_homogeneous_monic_relation, -, -, h_loc_19040⟩ := analytic_continuity_eq_1 (d + 2) (u 0).2
  obtain ⟨y, hy⟩ := exists_linear_factorization_of_monic h_monic_17 exists_weighted_homogeneous_monic_relation
  have scaled_root_bound : ∀ j, (monic_of_monic_specializations (u 0).2).IsRoot (y j) := by
    intro j
    rw [hy, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  choose T h_mem_1944 hyT using fun j => h_loc_11894.2.2 (y j) (Or.inr (scaled_root_bound j))
  set U : Fin (d + 2) → Set ℂ := fun j =>
    {z | z.re ∈ Ioo (a (T j)) (a (T j + 1)) ∧ z.im < (y j).im + (h' - (β t).im)} with hU
  have hUo : ∀ j, IsOpen (U j) := fun j =>
    (isOpen_Ioo.preimage continuous_re).inter (isOpen_lt continuous_im continuous_const)
  have hyU : ∀ j, y j ∈ U j := by
    intro j
    refine ⟨?_, by linarith⟩
    rw [hyT j]
    exact h_loc_11894.2.1 (T j) (h_mem_1944 j)
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, ball (y j) δ ⊆ U j := by
    refine Filter.eventually_all.2 fun j => ?_
    obtain ⟨h_arg_13111, h_arg_544, hsub⟩ := Metric.isOpen_iff.mp (hUo j) (y j) (hyU j)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h_arg_544)] with δ hδ
    exact (ball_subset_ball (le_of_lt hδ)).trans hsub
  obtain ⟨δ, h_loc_23227, h_lt_109⟩ := (hδ.and self_mem_nhdsWithin).exists
  have hsnd : Tendsto (fun s => (u s).2) (𝓝 0) (𝓝 (u 0).2) := (continuous_snd.tendsto _).comp hu
  filter_upwards [hsnd.eventually (h_loc_19040 y hy δ h_lt_109)] with s hs
  obtain ⟨y', hy', hyy'⟩ := hs
  intro w col hw hcol
  ext i
  simp only [OrderedRootData.at, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and]
  have h_loc_4750 := (hcol.2 i).2
  constructor
  · rintro ⟨twisted_real_part_cosine_bound, -⟩
    exact eq_of_mem_successive_intervals ha h_loc_4750 twisted_real_part_cosine_bound
  · intro hci
    rw [hci] at h_loc_4750
    refine ⟨h_loc_4750, ?_⟩
    have hz : (∏ j, (X - C (y' j))).IsRoot (Q.R.y w.exists_integral_polynomial_simple_root i) := by
      rw [← hy']
      have hp := Q.R.prod w.exists_integral_polynomial_simple_root
      have h1 : (w.exists_integral_polynomial_simple_root).1 = (u s).2 := by simp [Num_100.exists_integral_polynomial_simple_root, hw]
      rw [h1] at hp
      rw [hp, IsRoot, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    obtain ⟨j, hj⟩ := root_of_prod_linear_factors hz
    have h_lt_414 : Q.R.y w.exists_integral_polynomial_simple_root i ∈ U j := by
      refine h_loc_23227 j ?_
      rw [hj, mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt (norm_le_pi_norm (y' - y) j) hyy'
    have h_loc_547 : T j = t := eq_of_mem_successive_intervals ha h_lt_414.1 h_loc_4750
    have h_loc_23498 : y j = β t := by rw [hyT j, h_loc_547]
    have := h_lt_414.2
    rw [h_loc_23498] at this
    linarith

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace.PolynomialContinuity_2
