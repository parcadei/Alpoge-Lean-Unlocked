import P.BranchedFiberData_M63081
import P.PrimeQuotientSubstitutionRelations_M39144
import P.ReductionNeZeroOfEven_M89814

namespace DualLieFrames.T

open CategoryTheory AlgebraicGeometry Matrix int_106 ComplexArithmetic.K Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : Equ_100} {e : Alg_100 →+* ℂ} {B : Abe_100 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ PairedCoreHypotheses.WittCoordinateLift B (e.comp (algebraMap M Alg_100))} {σ : RingAut ℂ}

theorem exists_lattice_lift {a : V (Fin g)} (h : a ∈ BranchedFiberData g) : ∃ l, exists_kernel_vector_or_bounded_multiplier l = a := by
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, AdjointGeneratingTriple.lattice_embedding_zero⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨l', rfl⟩ := b
    exact ⟨_, AdjointGeneratingTriple.weierstrass_p_add l l'⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [exists_kernel_vector_or_bounded_multiplier]⟩

theorem correspondence_map_linear (A : V (Fin g) ≃L[ℝ] (Fin g → ℂ)) :
    PeriodPairCorrespondence ((BranchedFiberData g).map A.toLinearEquiv.toLinearMap.toAddMonoidHom) := by
  refine ⟨discreteTopology_of_isOpen_singleton_zero ?_, by_contra fun c => ?_⟩
  · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
      (A.symm.continuous.comp continuous_subtype_val) using 1
    ext ⟨_, a, ha, rfl⟩
    obtain ⟨l, rfl⟩ := exists_lattice_lift ha
    have k : ∀ z : ℤ, ‖(z : ℝ)‖ < 1 → (z : ℝ) = 0 := fun z hz => by
      rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at hz
      exact_mod_cast Int.abs_lt_one_iff.1 hz
    simp only [Set.mem_singleton_iff, Subtype.ext_iff, Set.mem_preimage, Function.comp,
      mem_ball_zero_iff]
    change A _ = 0 ↔ ‖A.symm (A _)‖ < 1
    rw [A.symm_apply_apply, A.map_eq_zero_iff]
    exact ⟨fun e => by simp [e], fun e => Prod.ext
      (funext fun i => k _ (((norm_le_pi_norm (exists_kernel_vector_or_bounded_multiplier l).1 i).trans (norm_fst_le _)).trans_lt e))
      (funext fun i => k _ (((norm_le_pi_norm (exists_kernel_vector_or_bounded_multiplier l).2 i).trans (norm_snd_le _)).trans_lt e))⟩
  · obtain ⟨f, pair_eq_code_of_equality, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 c)
    have := lin_102 (N := f ∘ₗ A.toLinearEquiv.toLinearMap) fun l =>
      hf (Submodule.subset_span ⟨_, AddSubgroup.subset_closure ⟨l, rfl⟩, rfl⟩)
    exact pair_eq_code_of_equality (LinearMap.ext fun z => by simpa using LinearMap.congr_fun this (A.symm z))

theorem root_parameters_period_shift (h : Adj_101 Ω) {l : V (Fin g)} (hl : l ∈ BranchedFiberData g) : ∃ c : (Fin g → ℂ) → ℂ, Continuous c ∧
    ∀ z, weierstrass_root_parameters 4 Ω (z + eve_101 Ω l) = c z • weierstrass_root_parameters 4 Ω z := by
  obtain ⟨l, rfl⟩ := exists_lattice_lift hl
  obtain ⟨P, hP⟩ := h.exists_continuous_linear_equiv_uniformization
  refine ⟨fun z => (ex (((4 : ℕ) : ℂ) ^ 2 * (complex_of_rooted_direction_system (P.symm z + exists_kernel_vector_or_bounded_multiplier l).1 ⬝ᵥ P (P.symm z + exists_kernel_vector_or_bounded_multiplier l))))⁻¹ *
    (ex (((4 : ℕ) : ℂ) ^ 2 * sym (P.symm z) (exists_kernel_vector_or_bounded_multiplier l)) *
      ex (((4 : ℕ) : ℂ) ^ 2 * (complex_of_rooted_direction_system (P.symm z).1 ⬝ᵥ P (P.symm z)))), ?_, fun z => ?_⟩
  · have := differentiable_ex_2.continuous
    refine Continuous.mul (Continuous.inv₀ ?_ fun _ => ex_ne_zero_2 _) ?_ <;>
      simp only [sym, complex_of_rooted_direction_system, dotProduct] <;> fun_prop
  · obtain ⟨a, rfl⟩ := P.surjective z
    have := h.even_theta_lattice_translate (m := 4) (by decide) a l
    rw [h.four_tuple_congr, h.four_tuple_congr, ← hP, map_add] at this
    simp only [P.symm_apply_apply]
    rw [mul_smul, mul_smul, ← this, ← hP, map_add, inv_smul_smul₀ (ex_ne_zero_2 _)]

theorem addition_law_map {T J : Type} [AddCommGroup T] {x : T → J → ℂ} (h : BihomogeneousAdditionLaw 2 x) (σ : RingAut ℂ) :
    BihomogeneousAdditionLaw 2 fun a i => σ (x a i) := by
  refine ⟨fun a e => h.ne a (funext fun i => by simpa using congrFun e i), fun i i' l => ?_⟩
  obtain ⟨P, h1, h2⟩ := h.law i i' l
  refine ⟨P.map σ, fun d hd => h1 fun c => hd (by rw [MvPolynomial.coeff_map, c, map_zero]),
    fun a b => ?_⟩
  rw [← map_prod, ← map_mul, ← map_mul, ← h2, ← MvPolynomial.eval₂_eq_eval_map]
  refine Eq.trans ?_ (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) _ P).symm
  congr 1
  funext s
  cases s <;> rfl

end DualLieFrames.T
