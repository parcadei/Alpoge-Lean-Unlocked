import P.ModelLiftingPrinciples_M96740

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace

private lemma monic_specialization_coeff {d : ℕ} (b : Fin d → ℂ) (j : Fin d) : (monic_of_monic_specializations b).coeff j = b j := by
  simp [monic_of_monic_specializations, coeff_X_pow, Fin.val_inj, j.isLt.ne]

private lemma monic_and_nat_degree_2 {d : ℕ} (b : Fin d → ℂ) : (monic_of_monic_specializations b).Monic ∧ (monic_of_monic_specializations b).natDegree = d := by
  have h := degree_sum_fin_lt b
  refine ⟨monic_X_pow_add h, ?_⟩
  rw [monic_of_monic_specializations, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow])]
  simp

private lemma monic_coordinates_injective {d : ℕ} : Function.Injective (monic_of_monic_specializations (d := d)) := by
  intro b b' h
  funext j
  have := congrArg (fun p : ℂ[X] => p.coeff j) h
  simpa [monic_specialization_coeff] using this

private def weierstrass_coefficients_of_frame {d : ℕ} (y : Fin d → ℂ) : Fin d → ℂ := fun i => (∏ j, (X - C (y j))).coeff i

private lemma polynomial_of_roots_eq_prod {d : ℕ} (y : Fin d → ℂ) : monic_of_monic_specializations (weierstrass_coefficients_of_frame y) = ∏ i, (X - C (y i)) := by
  have hm : (∏ i, (X - C (y i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (y i)
  have hd : (∏ i, (X - C (y i))).natDegree = d := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (y i)]
    simp
  have hs := hm.as_sum
  rw [hd] at hs
  rw [hs, monic_of_monic_specializations]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun i => C ((∏ i, (X - C (y i))).coeff i) * X ^ i) d

private lemma analytic_coeff_prod_linear {d : ℕ} (n : ℕ) :
    AnalyticOnNhd ℂ (fun y : Fin d → ℂ => (∏ i, (X - C (y i))).coeff n) univ := by
  have key := Finset.prod_induction (s := Finset.univ) (fun i : Fin d => fun y : Fin d → ℂ => X - C (y i))
    (fun P : (Fin d → ℂ) → ℂ[X] => ∀ n, AnalyticOnNhd ℂ (fun y => (P y).coeff n) univ) ?_ ?_ ?_
  · simpa only [Finset.prod_apply] using key n
  · intro P Q hP hQ m
    simp only [Pi.mul_apply, coeff_mul]
    exact Finset.analyticOnNhd_fun_sum _ fun (k : ℕ × ℕ) _ => (hP k.1).mul (hQ k.2)
  · intro m
    simp only [Pi.one_apply]
    exact analyticOnNhd_const
  · intro i _ m
    by_cases hm : m = 0
    · subst hm
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero]
      exact analyticOnNhd_const.sub ((ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℂ] ℂ).analyticOnNhd _)
    · simp only [coeff_sub, coeff_C, hm, ite_false, sub_zero]
      exact analyticOnNhd_const

private lemma analytic_on_neighborhood_auxiliary_map {d : ℕ} : AnalyticOnNhd ℂ (weierstrass_coefficients_of_frame (d := d)) univ :=
  AnalyticOnNhd.pi (f := fun (i : Fin d) (y : Fin d → ℂ) => (∏ j, (X - C (y j))).coeff i)
    fun i => analytic_coeff_prod_linear (i : ℕ)

private lemma exists_linear_factorization {d : ℕ} (b : Fin d → ℂ) : ∃ y : Fin d → ℂ, monic_of_monic_specializations b = ∏ i, (X - C (y i)) := by
  obtain ⟨hm, hd⟩ := monic_and_nat_degree_2 b
  have hc : (monic_of_monic_specializations b).roots.card = d := IsAlgClosed.card_roots_eq_natDegree.trans hd
  have hp := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (hc.trans hd.symm)
  obtain ⟨l, hl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = (monic_of_monic_specializations b).roots := ⟨_, Multiset.coe_toList _⟩
  rw [← hl] at hc hp
  rw [Multiset.coe_card] at hc
  refine ⟨fun i => l.get (Fin.cast hc.symm i), ?_⟩
  rw [← hp, Multiset.map_coe, Multiset.prod_coe]
  exact (Fin.prod_univ_fun_getElem l (fun a => X - C a)).symm.trans
    (Equiv.prod_comp (finCongr hc.symm) (fun j => X - C (l.get j))).symm

private lemma norm_root_le_one_add_sum_1 {d : ℕ} (b : Fin d → ℂ) {z : ℂ} (hz : (monic_of_monic_specializations b).IsRoot z) :
    ‖z‖ ≤ 1 + ∑ i, ‖b i‖ := by
  cases d with
  | zero => simp [monic_of_monic_specializations, IsRoot] at hz
  | succ n =>
    rcases le_or_gt ‖z‖ 1 with h | h
    · linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (b i)]
    · have hz' : z ^ (n + 1) = -∑ i, b i * z ^ (i : ℕ) := by
        simp [IsRoot, monic_of_monic_specializations, eval_finsetSum] at hz
        linear_combination hz
      have h1 : ‖z‖ ^ n * ‖z‖ ≤ ‖z‖ ^ n * ∑ i, ‖b i‖ := by
        rw [← pow_succ, ← norm_pow, hz', norm_neg, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.le (by omega)) (norm_nonneg _)
      have := le_of_mul_le_mul_left h1 (by positivity)
      linarith

private lemma exists_perm_of_linear_factors_eq {d : ℕ} (a c : Fin d → ℂ)
    (h : ∏ i, (X - C (a i)) = ∏ i, (X - C (c i))) : ∃ σ : Equiv.Perm (Fin d), a ∘ σ = c := by
  classical
  have hroots : ∀ e : Fin d → ℂ, (∏ i, (X - C (e i))).roots = Multiset.map e Finset.univ.val := by
    intro e
    have hf : (fun i => X - C (e i)) = (fun z => X - C z) ∘ e := rfl
    rw [Finset.prod_eq_multiset_prod, hf, ← Multiset.map_map, roots_multiset_prod_X_sub_C]
  have hm := congrArg Polynomial.roots h
  rw [hroots, hroots] at hm
  have hcard : ∀ z, Fintype.card {i // c i = z} = Fintype.card {i // a i = z} := by
    intro z
    have := congrArg (Multiset.count z) hm
    simp only [Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [eq_comm, Finset.card, Finset.filter_val] using this.symm
  let e : ∀ z, {i // c i = z} ≃ {i // a i = z} := fun z => Fintype.equivOfCardEq (hcard z)
  refine ⟨(Equiv.sigmaFiberEquiv c).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv a)), ?_⟩
  funext i
  simp [Equiv.sigmaFiberEquiv, Equiv.sigmaCongrRight]
  exact (e (c i) ⟨i, rfl⟩).2

private lemma exists_nearby_roots {d : ℕ} (b y : Fin d → ℂ) (hy : monic_of_monic_specializations b = ∏ i, (X - C (y i)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ b' in 𝓝 b, ∃ y' : Fin d → ℂ, monic_of_monic_specializations b' = ∏ i, (X - C (y' i)) ∧ ‖y' - y‖ < δ := by
  by_contra eva_108
  rw [Filter.not_eventually] at eva_108
  obtain ⟨bs, hbs, h_loc_9509⟩ := exists_seq_forall_of_frequently eva_108
  choose distinguished_filtration uniform_points_of_torsion_orbit_sum using fun n => exists_linear_factorization (bs n)
  obtain ⟨C0, analytic_geometry⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto bs hbs)
  have h_ne_zero_802 : 0 ≤ C0 := (norm_nonneg _).trans (analytic_geometry _ (mem_range_self 0))
  have scaled_root_bound : ∀ n i, (monic_of_monic_specializations (bs n)).IsRoot (distinguished_filtration n i) := by
    intro n i
    rw [uniform_points_of_torsion_orbit_sum n, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hbound : ∀ n, distinguished_filtration n ∈ closedBall (0 : Fin d → ℂ) (1 + d * C0) := by
    intro n
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_root_le_one_add_sum_1 _ (scaled_root_bound n i)).trans ?_
    gcongr
    calc ∑ j, ‖bs n j‖ ≤ ∑ _j : Fin d, C0 :=
          Finset.sum_le_sum fun j _ => (norm_le_pi_norm (bs n) j).trans (analytic_geometry _ (mem_range_self n))
      _ = d * C0 := by simp
  obtain ⟨a, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded isBounded_closedBall hbound
  have wed_100 : ∀ n, weierstrass_coefficients_of_frame (distinguished_filtration n) = bs n := fun n => monic_coordinates_injective ((polynomial_of_roots_eq_prod _).trans (uniform_points_of_torsion_orbit_sum n).symm)
  have hva : weierstrass_coefficients_of_frame a = b := by
    have h1 : Tendsto (fun n => weierstrass_coefficients_of_frame (distinguished_filtration (φ n))) atTop (𝓝 (weierstrass_coefficients_of_frame a)) :=
      (analytic_on_neighborhood_auxiliary_map.continuous.tendsto a).comp hlim
    have h2 : Tendsto (fun n => weierstrass_coefficients_of_frame (distinguished_filtration (φ n))) atTop (𝓝 b) :=
      (hbs.comp hφ.tendsto_atTop).congr fun n => (wed_100 (φ n)).symm
    exact tendsto_nhds_unique h1 h2
  have height_bound_prod : ∏ i, (X - C (a i)) = ∏ i, (X - C (y i)) := by rw [← polynomial_of_roots_eq_prod, hva, hy]
  obtain ⟨σ, hσ⟩ := exists_perm_of_linear_factors_eq a y height_bound_prod
  have h_loc_13659 : Tendsto (fun n => distinguished_filtration (φ n) ∘ σ) atTop (𝓝 y) := by
    rw [← hσ]
    exact ((continuous_pi fun i => continuous_apply (σ i)).tendsto a).comp hlim
  obtain ⟨n, hn⟩ := (h_loc_13659.eventually (ball_mem_nhds y hδ)).exists
  refine h_loc_9509 (φ n) ⟨distinguished_filtration (φ n) ∘ σ, ?_, by simpa [dist_eq_norm] using hn⟩
  rw [uniform_points_of_torsion_orbit_sum (φ n)]
  exact (Equiv.prod_comp σ (fun i => X - C (distinguished_filtration (φ n) i))).symm

theorem analytic_differential_estimate : analytic_differentiation_condition := by
  intro d b
  exact ⟨(monic_and_nat_degree_2 b).1, (monic_and_nat_degree_2 b).2, ⟨weierstrass_coefficients_of_frame, analytic_on_neighborhood_auxiliary_map, polynomial_of_roots_eq_prod⟩,
    fun b' h => monic_coordinates_injective h, fun y hy δ hδ => exists_nearby_roots b y hy hδ⟩

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
