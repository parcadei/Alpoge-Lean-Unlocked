import P.DifferentialValuationEstimate_M36587
import P.DerivationFrameBaseChange_M07212
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.IntegralFieldExtensions_3
open GT UniformBounds_1 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J
open IntermediateField (adjoin adjoin_le_iff subset_adjoin)
variable {k K : Type} [Field k] [Field K] [Algebra k K] {m : ℕ}

theorem mem_theta_addition_of_regular {n : ℕ} {D : Fin n → Derivation k K K} {g : K} (h : Regular_1 D m g) : g ∈ ThetaAdditionLaw D m := mem_valuation_submodule_iff.2 fun O o => by
  obtain ⟨a, u, e⟩ := h O o.1 o.2
  refine ⟨fun i => u i, fun i => (u i).2, ?_⟩
  rw [one_mul, ← map_pow]
  exact (O.valuation_le_iff _ _).2 ⟨a, e.symm⟩

theorem norm_kronecker_eq_mul (m0 : 0 < m) (h : Ari_100 k K m) : IterateUpperBound m k K := by
  obtain ⟨σ, _, _, z, D, exists_valuation_comparison_family, g, symmetric_shear_conjugation, hg⟩ := h
  have e := (Fintype.equivFin σ).symm
  have r : ∀ a, PairedRepresentationBounds D m (fun _ => 1) a → Regular_1 (D ∘ e) m a := fun a ha => derivation_frame_base_change fun O o => by
    obtain ⟨u, hu, le⟩ := ha O o
    refine ⟨u ∘ e, fun i => hu _, ?_⟩
    rwa [show eval_complexity_bound (D ∘ e) (u ∘ e) = eval_complexity_bound D u from Matrix.det_submatrix_equiv_self e (Matrix.of fun a b => D a (u b))]
  refine ⟨_, z ∘ e, D ∘ e, m, g, (isTranscendenceBasis_equiv e).2 exists_valuation_comparison_family.tb, Matrix.ext fun a b => (exists_valuation_comparison_family.dual _ _).trans ?_, m0, le_rfl, symmetric_shear_conjugation,
    r g fun O o => (hg O o).mono ((inv_le_one₀ (dot_one_pos_of_nonneg z O)).2 (one_le_height z O)), fun i => ?_⟩
  · simp [Matrix.one_apply]
  · rw [mul_comm]
    exact r _ fun O o => (hg O o).smul ((mul_inv_le_iff₀ (dot_one_pos_of_nonneg z O)).2 ((log_height_le_of_comparison z O (e i)).trans_eq (one_mul _).symm))

theorem uniform_points_of_ideal_extension_1 (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition) : UniformPoints_1.intermediate_field_degree_bound_1 := by
  intro bdd N
  choose m₀ hm using bdd
  obtain ⟨m, m0, mm⟩ : ∃ m > 0, ∀ n ≤ N, m₀ n ≤ m := ⟨∑ n ∈ Finset.range (N + 1), m₀ n + 1, Nat.succ_pos _, fun n h =>
    (Finset.single_le_sum (f := m₀) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le h))).trans (Nat.le_succ _)⟩
  refine ⟨m, fun k K _ _ _ _ _ t gt => norm_kronecker_eq_mul m0 ?_⟩
  obtain ⟨fg, n, z, D, _, _, tb, mollify_support_and_fderiv, -⟩ := id gt
  have nN : n ≤ N := by
    rw [← tb.cardinalMk_eq_trdeg, Cardinal.mk_fin] at t
    exact_mod_cast t
  have gen : ∀ B : IntermediateField k K, (∀ g ∈ ThetaAdditionLaw D m, ∀ g' ∈ ThetaAdditionLaw D m, g / g' ∈ B) → ∀ x, x ∈ B := fun B hB x =>
    ((hm n m (mm n nN) k K z D UniformBounds_1.IntegralFieldExtensions_3.exists_iterate_stable_prime_subset gt tb mollify_support_and_fderiv).ge.trans (adjoin_le_iff.2 (by
      rintro _ ⟨g, g', r, r', rfl⟩
      exact hB g (mem_theta_addition_of_regular r) g' (mem_theta_addition_of_regular r')))) IntermediateField.mem_top
  refine (uniform_algebra_bounds_of_dehomogenization k K fg (Fin n) z D ⟨fg, tb, fun a b => congrFun (congrFun mollify_support_and_fderiv a) b⟩ m).2.2.2.1.2 ⟨fun b => ?_,
    ⟨fun x => isAlgebraic_algebraMap (⟨x, gen _ (fun g r g' r' => subset_adjoin _ _ (Set.mem_setOf.2 ⟨g, r, g', r', rfl⟩)) x⟩ :
      adjoin k {a | ∃ g ∈ ThetaAdditionLaw D m, ∃ g' ∈ ThetaAdditionLaw D m, a = g / g'})⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | p
  · exact one_ne_zero ((Submodule.eq_bot_iff _).1 b 1 (mem_theta_addition_of_regular fun O _ _ => ⟨1, Fin.elim0, by simp⟩))
  · obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (gen ⊥ (fun g r g' _ => by
      rw [(Submodule.eq_bot_iff _).1 b g r, zero_div]
      exact zero_mem _) (z ⟨0, p⟩))
    exact tb.1.transcendental ⟨0, p⟩ (by rw [← hc]; exact isAlgebraic_algebraMap c)
end UniformPoints_1.IntegralFieldExtensions_3
