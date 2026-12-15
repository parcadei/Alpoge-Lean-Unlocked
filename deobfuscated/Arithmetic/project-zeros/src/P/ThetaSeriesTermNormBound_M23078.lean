import Mathlib
import P.CubicSplittingHeightData_M33870
import P.ExistsAevalCompatibleSpecialization_M00242
import P.RealPlaceFactor_M01772
import P.ThetaSeriesLatticeTerm_M92631

namespace Deduction_1

namespace graded_family_bound_2

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma norm_theta_series_term (A : Finset {v : InfinitePlace K // v.IsReal}) (a : K)
    (Y : InfinitePlace K → ℝ) :
    ‖theta_series_lattice_term A a Y‖ = (∏ v ∈ A, v.1 a) *
      Real.exp (-(Real.pi * ∑ v : InfinitePlace K, (v.mult : ℝ) * Y v * v a ^ 2)) := by
  rw [theta_series_lattice_term, norm_mul, norm_prod, Complex.norm_exp]
  congr 1
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [Complex.norm_real, norm_embedding_of_isReal]

theorem norm_theta_term_antitone (A : Finset {v : InfinitePlace K // v.IsReal}) (a : K)
    (Y Y' : InfinitePlace K → ℝ) (hY : ∀ v, Y v ≤ Y' v) :
    ‖theta_series_lattice_term A a Y'‖ ≤ ‖theta_series_lattice_term A a Y‖ := by
  rw [norm_theta_series_term, norm_theta_series_term]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun v _ ↦ ?_) Real.pi_pos.le))) (Finset.prod_nonneg fun v _ ↦ by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hY v) (Nat.cast_nonneg _))
    (sq_nonneg _)

open scoped Classical in
private lemma norm_theta_term_le (A : Finset {v : InfinitePlace K // v.IsReal}) (a : K)
    (Y : InfinitePlace K → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (hY : ∀ v, δ ≤ Y v) :
    ‖theta_series_lattice_term A a Y‖ ≤ ‖mixedEmbedding K a‖ ^ A.card *
      Real.exp (-(Real.pi * δ * ‖mixedEmbedding K a‖ ^ 2)) := by
  classical
  have hle : ∀ w : InfinitePlace K, w a ≤ ‖mixedEmbedding K a‖ := fun w ↦ by
    rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
    exact (mixedEmbedding.normAtPlace_apply w a).symm.le.trans
      (Finset.le_sup' (fun w ↦ mixedEmbedding.normAtPlace w (mixedEmbedding K a))
        (Finset.mem_univ w))
  obtain ⟨w₀, -, hw₀⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    (H := Finset.univ_nonempty) (fun w ↦ mixedEmbedding.normAtPlace w (mixedEmbedding K a))
  have hn : ‖mixedEmbedding K a‖ = w₀ a := by
    rw [mixedEmbedding.norm_eq_sup'_normAtPlace, hw₀, mixedEmbedding.normAtPlace_apply]
  rw [norm_theta_series_term]
  have height_bound_prod : ∏ v ∈ A, v.1 a ≤ ‖mixedEmbedding K a‖ ^ A.card := by
    calc ∏ v ∈ A, v.1 a ≤ ∏ v ∈ A, ‖mixedEmbedding K a‖ :=
          Finset.prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦ hle v.1
      _ = _ := Finset.prod_const _
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-(Real.pi * ∑ v : InfinitePlace K, (v.mult : ℝ) * Y v * v a ^ 2)) ≤
      Real.exp (-(Real.pi * δ * ‖mixedEmbedding K a‖ ^ 2)) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
    have h_loc_5629 : ∀ v ∈ (Finset.univ : Finset (InfinitePlace K)),
        0 ≤ (v.mult : ℝ) * Y v * v a ^ 2 := fun v _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hδ.trans (hY v))) (sq_nonneg _)
    calc δ * ‖mixedEmbedding K a‖ ^ 2 = (1 * δ) * w₀ a ^ 2 := by rw [hn, one_mul]
      _ ≤ ((w₀.mult : ℝ) * Y w₀) * w₀ a ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul one_le_mult (hY w₀) hδ (Nat.cast_nonneg _))
            (sq_nonneg _)
      _ ≤ _ := Finset.single_le_sum h_loc_5629 (Finset.mem_univ w₀)
  exact mul_le_mul height_bound_prod parabolic_lie_automorphism_exp_of_nilpotent_ad (Real.exp_pos _).le (by positivity)

private lemma gaussian_pow_le_inv_pow (δ : ℝ) (hδ : 0 < δ) (k d : ℕ) :
    ∃ C : ℝ, ∀ u : ℝ, 0 < u →
      u ^ k * Real.exp (-(Real.pi * δ * u ^ 2)) ≤ C * u ^ (-((d : ℝ) + 1)) := by
  refine ⟨max 1 ((k + d + 1).factorial / (Real.pi * δ) ^ (k + d + 1)), fun u hu ↦ ?_⟩
  have hpd : 0 < Real.pi * δ := mul_pos Real.pi_pos hδ
  have hr : u ^ (-((d : ℝ) + 1)) = (u ^ (d + 1))⁻¹ := by
    rw [Real.rpow_neg hu.le, ← Nat.cast_succ, Real.rpow_natCast]
  rcases le_or_gt u 1 with h1 | h1
  · have hk : u ^ k ≤ 1 := pow_le_one₀ hu.le h1
    have he : Real.exp (-(Real.pi * δ * u ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hpd.le (sq_nonneg u)))
    have e1 : u ^ k * Real.exp (-(Real.pi * δ * u ^ 2)) ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul hk he (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    have e2 : 1 ≤ u ^ (-((d : ℝ) + 1)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu h1
        (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
    calc _ ≤ 1 := e1
      _ ≤ u ^ (-((d : ℝ) + 1)) := e2
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  · obtain ⟨x, h_arg_1444⟩ : ∃ x, x = Real.pi * δ * u ^ 2 := ⟨_, rfl⟩
    rw [← h_arg_1444]
    have hx : 0 < x := by rw [h_arg_1444]; positivity
    have h0 := Real.pow_div_factorial_le_exp x hx.le (k + d + 1)
    rw [div_le_iff₀ (by positivity)] at h0
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-x) * x ^ (k + d + 1) ≤ (k + d + 1).factorial := by
      calc Real.exp (-x) * x ^ (k + d + 1)
          ≤ Real.exp (-x) * (Real.exp x * (k + d + 1).factorial) :=
            mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le
        _ = (k + d + 1).factorial := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [hr, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have ten_101 : u ^ k * u ^ (d + 1) ≤ u ^ (2 * (k + d + 1)) := by
      rw [← pow_add]; exact pow_le_pow_right₀ h1.le (by omega)
    have hxm : x ^ (k + d + 1) = (Real.pi * δ) ^ (k + d + 1) * u ^ (2 * (k + d + 1)) := by
      rw [h_arg_1444, mul_pow, ← pow_mul]
    calc u ^ k * Real.exp (-x) * u ^ (d + 1) = Real.exp (-x) * (u ^ k * u ^ (d + 1)) := by ring
      _ ≤ Real.exp (-x) * u ^ (2 * (k + d + 1)) :=
          mul_le_mul_of_nonneg_left ten_101 (Real.exp_pos _).le
      _ = Real.exp (-x) * x ^ (k + d + 1) / (Real.pi * δ) ^ (k + d + 1) := by
          rw [hxm]; field_simp
      _ ≤ (k + d + 1).factorial / (Real.pi * δ) ^ (k + d + 1) :=
          div_le_div_of_nonneg_right parabolic_lie_automorphism_exp_of_nilpotent_ad (by positivity)
      _ ≤ _ := le_max_right _ _

private lemma summable_lattice_gaussian_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] (k : ℕ) (δ : ℝ)
    (hδ : 0 < δ) :
    Summable (fun z : L ↦ ‖(z : E)‖ ^ k * Real.exp (-(Real.pi * δ * ‖(z : E)‖ ^ 2))) := by
  classical
  obtain ⟨C, hC⟩ := gaussian_pow_le_inv_pow δ hδ k (Module.finrank ℤ L)
  have hr : -((Module.finrank ℤ L : ℝ) + 1) < -(Module.finrank ℤ L : ℝ) := by linarith
  have hs := ((ZLattice.summable_norm_rpow L _ hr).mul_left C).add
    (hasSum_ite_eq (0 : L) (1 : ℝ)).summable
  refine Summable.of_nonneg_of_le (fun z ↦ by positivity) (fun z ↦ ?_) hs
  by_cases hz : z = 0
  · subst hz
    simp only [ZeroMemClass.coe_zero, norm_zero, ite_true]
    rw [Real.zero_rpow (by linarith)]
    rcases k with _ | k <;> simp
  · simp only [hz, ite_false, add_zero]
    have hz' : (z : E) ≠ 0 := by simpa using hz
    exact hC _ (norm_pos_iff.mpr hz')

open scoped Classical in
private lemma summable_mixed_embedding_gaussian (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (k : ℕ)
    (δ : ℝ) (hδ : 0 < δ) :
    Summable (fun a : (S : Set K) ↦ ‖mixedEmbedding K (a : K)‖ ^ k *
      Real.exp (-(Real.pi * δ * ‖mixedEmbedding K (a : K)‖ ^ 2))) := by
  let I : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 S hS
  let φ : ↥(S : Set K) → mixedEmbedding.idealLattice K I := fun a ↦
    ⟨mixedEmbedding K a, (mixedEmbedding.mem_idealLattice K I).mpr ⟨a, by simp [I], rfl⟩⟩
  have hφ : Function.Injective φ := fun a b h ↦
    Subtype.ext (mixedEmbedding_injective K (congrArg Subtype.val h))
  have h := summable_lattice_gaussian_pow (mixedEmbedding.idealLattice K I) k δ hδ
  have h2 := h.comp_injective hφ
  exact h2

theorem theta_series_term_norm_bound (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (Y : InfinitePlace K → ℝ) (hY : ∀ v, 0 < Y v) :
    Summable (fun a : (S : Set K) ↦ ‖theta_series_lattice_term A (a : K) Y‖) := by
  classical
  obtain ⟨δ, hδ, h_arg_6974⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ v, δ ≤ Y v :=
    ⟨Finset.univ.inf' Finset.univ_nonempty Y, (Finset.lt_inf'_iff _).mpr fun v _ ↦ hY v,
      fun v ↦ Finset.inf'_le _ (Finset.mem_univ v)⟩
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun a ↦ norm_theta_term_le A a Y δ hδ.le h_arg_6974)
    (summable_mixed_embedding_gaussian S hS A.card δ hδ)

open scoped Classical in
private lemma exists_pos_lower_bound_mixed_embedding (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : K, a ∈ S → a ≠ 0 → ε ≤ ‖mixedEmbedding K a‖ := by
  let I : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 S hS
  have hopen := isOpen_discrete ({0} : Set (mixedEmbedding.idealLattice K I))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 rfl
  refine ⟨ε, hε, fun a ha ha0 ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  let z : mixedEmbedding.idealLattice K I :=
    ⟨mixedEmbedding K a, (mixedEmbedding.mem_idealLattice K I).mpr ⟨a, by simpa [I] using ha, rfl⟩⟩
  have hz : z ∈ Metric.ball (0 : mixedEmbedding.idealLattice K I) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hlt
  have h_loc_8439 : z = 0 := hball hz
  apply ha0
  have h0 : mixedEmbedding K a = 0 := congrArg Subtype.val h_loc_8439
  exact mixedEmbedding_injective K (h0.trans (map_zero _).symm)

theorem theta_series_uniform_decay (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C c : ℝ, 0 < c ∧ ∀ Y : InfinitePlace K → ℝ, (∀ v, δ ≤ Y v) → ∀ t : ℝ, 1 ≤ t →
      ∑' a : {b : K // b ∈ S ∧ b ≠ 0}, ‖theta_series_lattice_term A (a : K) (fun v ↦ t * Y v)‖ ≤ C * Real.exp (-c * t) := by
  classical
  obtain ⟨ε, hε, h_arg_13893⟩ := exists_pos_lower_bound_mixed_embedding S hS
  obtain ⟨G, hG⟩ : ∃ G : {b : K // b ∈ S ∧ b ≠ 0} → ℝ, G = fun a : {b : K // b ∈ S ∧ b ≠ 0} ↦
      ‖mixedEmbedding K (a : K)‖ ^ A.card *
        Real.exp (-(Real.pi * δ * ‖mixedEmbedding K (a : K)‖ ^ 2)) := ⟨_, rfl⟩
  have h_le_3485 : Summable G := by
    have h := summable_mixed_embedding_gaussian S hS A.card δ hδ
    have h2 := h.comp_injective (i := fun a : {b : K // b ∈ S ∧ b ≠ 0} ↦
      (⟨a.1, a.2.1⟩ : ↥(S : Set K))) (fun a b h ↦ by simpa [Subtype.ext_iff] using h)
    rw [hG]
    exact h2
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.pi * δ * ε ^ 2 := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hc]; positivity
  refine ⟨Real.exp c * ∑' a, G a, c, hcpos, fun Y hY t ht ↦ ?_⟩
  have hbound : ∀ a : {b : K // b ∈ S ∧ b ≠ 0}, ‖theta_series_lattice_term A (a : K) (fun v ↦ t * Y v)‖ ≤
      Real.exp c * Real.exp (-c * t) * G a := by
    intro a
    have h1 := norm_theta_term_le A (a : K) (fun v ↦ t * Y v) (t * δ)
      (mul_nonneg (by linarith) hδ.le) (fun v ↦ mul_le_mul_of_nonneg_left (hY v) (by linarith))
    refine h1.trans ?_
    have hu := h_arg_13893 a a.2.1 a.2.2
    rw [hG]
    dsimp only
    obtain ⟨u, h_arg_6372⟩ : ∃ u, u = ‖mixedEmbedding K (a : K)‖ := ⟨_, rfl⟩
    rw [← h_arg_6372] at hu ⊢
    rw [show Real.exp c * Real.exp (-c * t) * (u ^ A.card * Real.exp (-(Real.pi * δ * u ^ 2)))
        = u ^ A.card * Real.exp (c + -c * t + -(Real.pi * δ * u ^ 2)) by
      rw [Real.exp_add, Real.exp_add]; ring]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg (hε.le.trans hu) _)
    have hε2 : ε ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hε.le hu 2
    have hpd : 0 < Real.pi * δ := mul_pos Real.pi_pos hδ
    have key : 0 ≤ (Real.pi * δ) * ((t - 1) * (u ^ 2 - ε ^ 2)) :=
      mul_nonneg hpd.le (mul_nonneg (by linarith) (by linarith))
    rw [hc]
    nlinarith [key]
  have hsum : Summable (fun a : {b : K // b ∈ S ∧ b ≠ 0} ↦
      ‖theta_series_lattice_term A (a : K) (fun v ↦ t * Y v)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound (h_le_3485.mul_left _)
  calc ∑' a : {b : K // b ∈ S ∧ b ≠ 0}, ‖theta_series_lattice_term A (a : K) (fun v ↦ t * Y v)‖
      ≤ ∑' a, Real.exp c * Real.exp (-c * t) * G a :=
        Summable.tsum_le_tsum hbound hsum (h_le_3485.mul_left _)
    _ = Real.exp c * (∑' a, G a) * Real.exp (-c * t) := by rw [tsum_mul_left]; ring

end graded_family_bound_2

end Deduction_1
