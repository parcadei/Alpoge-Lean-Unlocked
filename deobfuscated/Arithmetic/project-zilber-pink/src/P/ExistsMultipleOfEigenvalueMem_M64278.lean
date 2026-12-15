import P.MemOfCoordinateExtension_M77265

set_option autoImplicit false

noncomputable section
namespace finite_scale_index.N.A
open Module Submodule Filter Topology
variable {G : Type} [LieRing G] [LieAlgebra ℝ G]

structure ArithmeticProjectorData {Φ : Type} (ρ : Φ → G →+ G) (φ₁ : Φ) : Prop where
  r1 : ∀ (S : Submodule ℝ G) x, (∀ φ, ρ φ x ∈ S) → x ∈ S
  r2 : ∀ φ ψ u x, ρ φ ⁅ρ ψ u, x⁆ = ⁅ρ ψ u, ρ φ x⁆
  add_le_mul_add_div : ∀ ψ u, ρ φ₁ (ρ ψ u) = ρ ψ u
def GradedDomain {Φ : Type} (ρ : Φ → G →+ G) (S : Submodule ℝ G) : Prop := ∀ φ, ∀ x ∈ S, ρ φ x ∈ S

theorem map_mem_of_mem_isup {κ : Sort _} {S : κ → Submodule ℝ G} {P : Submodule ℝ G} (f : G →+ G) (h : ∀ i, ∀ x ∈ S i, f x ∈ P) :
    ∀ x ∈ ⨆ i, S i, f x ∈ P := fun _ hx =>
  iSup_induction S (motive := fun x => f x ∈ P) hx h (by simp) fun x y a b => by simpa using add_mem a b

namespace ArithmeticProjectorData
variable {Φ : Type} {ρ : Φ → G →+ G} {φ₁ : Φ} (R : ArithmeticProjectorData ρ φ₁) {W : ℤ → Submodule ℝ G} {H : G}
include R
theorem exists_multiple_of_eigenvalue_mem : PolynomialListBounds (GradedDomain ρ) := by
  refine ⟨fun S a φ x h => (mem_iInf _).2 fun i => a i φ x ((mem_iInf _).1 h i),
    fun S a φ => map_mem_of_mem_isup _ fun i x h => mem_iSup_of_mem i (a i φ x h), fun S a φ x h => mem_matrix_centralizer_iff.2 fun s m => ?_,
    fun S a φ => map_mem_of_mem_isup _ fun s => map_mem_of_mem_isup _ fun m => ?_⟩
  · rw [← lie_skew, neg_eq_zero]
    refine R.r1 (LinearMap.ker (ad (ρ φ x))) s fun ψ => ?_
    show ⁅ρ φ x, ρ ψ s⁆ = 0
    rw [← lie_skew, ← R.r2, mem_matrix_centralizer_iff.1 h _ (a ψ s m), map_zero, neg_zero]
  · rintro _ ⟨x, rfl⟩
    refine R.r1 ⟨⟨⟨{s | ∀ x : G, ρ φ ⁅s, x⁆ ∈ associated_submodule_1 S}, fun a b x => by rw [add_lie, map_add]; exact add_mem (a x) (b x)⟩,
      fun x => by simp⟩, fun c s a x => by simpa using a (c • x)⟩ s (fun ψ x => ?_) x
    rw [R.r2]
    exact mem_iSup_of_mem _ (mem_iSup_of_mem (a ψ s m) ⟨_, rfl⟩)
theorem weighted_monomial_mem (h : ∀ b, GradedDomain ρ (W b)) (s : WeightFiltrationSplitting W H) : WeightFiltrationSplitting W (ρ φ₁ H) := fun b x m =>
  R.r1 ((W (b + 1)).comap (ad (ρ φ₁ H) - (b : ℝ) • (1 : End ℝ G) :)) x fun ψ => by
    have := h _ φ₁ _ (s b _ (h b ψ x m))
    rwa [map_sub, ← lie_skew, map_neg, R.r2, lie_skew, Int.cast_smul_eq_zsmul, map_zsmul, R.add_le_mul_add_div,
      ← Int.cast_smul_eq_zsmul ℝ] at this
theorem isolate_weight_component (F : BoundedLieFiltration W) (s : WeightFiltrationSplitting W (ρ φ₁ H)) (c : ℝ) : GradedDomain ρ (ev (ρ φ₁ H) c) := fun φ x m => mem_matrix_space_eval.2 (by
  by_cases n : x = 0
  · simp [n]
  obtain ⟨b, rfl, -⟩ := F.finrank_adjoin_le_card_of_galois_labels s n (mem_matrix_space_eval.1 m)
  rw [← R.r2, mem_matrix_space_eval.1 m, Int.cast_smul_eq_zsmul, map_zsmul, Int.cast_smul_eq_zsmul])
theorem valuation_approximation_of_dedekind [FiniteDimensional ℝ G] (F : BoundedLieFiltration W) (h : ∀ b, GradedDomain ρ (W b)) {r : ℕ} {e f : Fin r → G} (E : DifferentialGeneratingSystem e f) {l : Fin r → ℝ}
    (analytic_at_of_local_condition : ∀ i, 0 < l i) (ana_103 : StrictAnti l) (s : WeightFiltrationSplitting W (DifferentialGeneratingSystem.power_series_lift_of_generators e f l)) {t : Finset (Fin r)} (up : ∀ i ∈ t, ∀ j ∉ t, i < j) :
    (∀ z ∈ W 0, matrix_transform_compatible z (ev (DifferentialGeneratingSystem.analytic_sequence_of_auxiliary_hypotheses e f t) 2)) ∧ GradedDomain ρ (ev (DifferentialGeneratingSystem.analytic_sequence_of_auxiliary_hypotheses e f t) 2) := by
  have st : ∀ z ∈ W 0, matrix_transform_compatible z (ev (DifferentialGeneratingSystem.analytic_sequence_of_auxiliary_hypotheses e f t) 2) := fun z => E.trace_span_of_paired_scalars analytic_at_of_local_condition (fun i a j b => ana_103 (up i a j b))
    (fun i => F.iterated_ratio_analytic_criterion (F.wei_121 s (E.lie_lift_transfer_eq_zero l i)) 0) fun x m n c k => by
      obtain ⟨b, rfl, q⟩ := F.finrank_adjoin_le_card_of_galois_labels s n k
      exact_mod_cast (q 0).1 m
  have s' := R.weighted_monomial_mem h s
  obtain ⟨u, h1, h2, h3⟩ := F.conj s s'
  have := E.exists_intermediate_field_with_indep_generators analytic_at_of_local_condition ana_103 (R.exists_multiple_of_eigenvalue_mem.map u h1) (fun c => by
    convert R.isolate_weight_component F s' c using 1
    ext x
    obtain ⟨x, rfl⟩ := u.surjective x
    rw [mem_map_equiv, u.symm_apply_apply, mem_matrix_space_eval, mem_matrix_space_eval, ← h2, ← map_smul, u.injective.eq_iff]) t
  exact ⟨st, h3 _ (st _ (F.wei_121 s (lie_self _))) (st _ (F.wei_121 s' (lie_self _))) ▸ this⟩
end ArithmeticProjectorData

variable {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ}
section
variable {θ : G →ₗ[ℝ] G} {y w N N' : G} {a b : ℝ}
variable (κ θ y) in
def ScaledAdjointPair_1 (u : G) : G →ₗ[ℝ] ℝ := ⟨⟨fun N => ApproximateQuadraticForm κ θ ⁅galois_double_theta_translate y N, u⁆ u, fun a b => by
  simp only [galois_double_theta_translate, add_lie, smul_add, map_add, LinearMap.add_apply]⟩, fun c a => by
  simp only [galois_double_theta_translate, smul_lie, map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
  ring⟩
theorem torsion_bound_add_smul (h : N ∈ uniformized_torsion_subgroup κ θ y w a) (h' : N' ∈ uniformized_torsion_subgroup κ θ y w b) {s : ℝ} (s0 : 0 ≤ s) : N + s • N' ∈ uniformized_torsion_subgroup κ θ y w (a + s * b) :=
  ⟨add_mem h.1 (smul_mem _ _ h'.1), fun u m => by
    show _ ≤ ScaledAdjointPair_1 κ θ y u _
    rw [map_add, map_smul, add_mul, mul_assoc]
    exact add_le_add (h.2 u m) (mul_le_mul_of_nonneg_left (h'.2 u m) s0)⟩
theorem nonneg_sum_mem_torsion_subgroup {ι : Type} [Fintype ι] {N : ι → G} {t : ι → ℝ} (h : ∀ j, N j ∈ uniformized_torsion_subgroup κ θ y w 0) (t0 : ∀ j, 0 ≤ t j) :
    ∑ j, t j • N j ∈ uniformized_torsion_subgroup κ θ y w 0 := ⟨sum_mem fun j _ => smul_mem _ _ (h j).1, fun u m => by
  show _ ≤ ScaledAdjointPair_1 κ θ y u _
  rw [map_sum, zero_mul]
  exact Finset.sum_nonneg fun j _ => (mul_nonneg (t0 j) ((zero_mul _).ge.trans ((h j).2 u m))).trans_eq
    ((ScaledAdjointPair_1 κ θ y u).map_smul _ _).symm⟩
theorem torsion_mem_at_zero (C : LocalProjectiveCoordinates κ θ) (a0 : 0 ≤ a) (h : N ∈ uniformized_torsion_subgroup κ θ y w a) : N ∈ uniformized_torsion_subgroup κ θ y w 0 :=
  ⟨h.1, fun u m => (mul_le_mul_of_nonneg_right a0 (C.dot_mul_vec_nonneg_of_mem u)).trans (h.2 u m)⟩
end

variable [TopologicalSpace G]
structure BoundedArithmeticTheta (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ ex : G → G →ₗ[ℝ] G) (X : Set G) (p : G → ∀ r, (Fin r → G) → Prop)
    (T : G → G → G → Prop) : Prop where
  minimal_prime_eq_ker_aeval : ∀ y ∈ X, CentralFixedElement κ (θ y) y (p y)
  exists_rational_intertwiner_of_weight_vanishing : ∀ y v, θ y v = v + (2 : ℝ) • ⁅y, ⁅y, v⁆⁆
  wt : ∀ y ∈ X, ∀ r e, p y r e → ∀ (m : Fin r → ℝ) (x : G), x ≠ 0 → (∀ i, ⁅transfer_derivation_bounds e (θ y ∘ e) i, x⁆ = m i • x) →
    ∑ i, |m i| ≤ 2 ∧ ∀ i, ∃ k : ℤ, m i = k
  scale_dominates_trace_sum_mul : ∀ y ∈ X, ∀ r e (t : Fin r → ℝ), p y r e → (∀ i, 0 < t i) →
    T (∑ i, (-2 * (t i - 1)) • e i) y (y + ∑ i, ((t i - 1) • e i + ((t i)⁻¹ - 1) • θ y (e i)))
  lie : ∀ Z x y, ex Z ⁅x, y⁆ = ⁅ex Z x, ex Z y⁆
  iso : ∀ Z x y, κ (ex Z x) (ex Z y) = κ x y
  mem : ∀ Z, ∀ y ∈ X, ex Z y ∈ X
  inv : ∀ Z v, ex Z (ex (-Z) v) = v
  isolate_weight_component : ∀ Z (c : ℝ) v, ⁅Z, v⁆ = c • v → ex Z v = Real.exp c • v
  iterated_ratio_analytic_criterion : ∀ Z S, matrix_transform_compatible Z S → ∀ v ∈ S, ex Z v ∈ S
  cont : ∀ v, Continuous fun Z => ex Z v
  eventually_analytic_orbit_relation : ∀ Z Y x y, T Y x y → T (ex Z Y) (ex Z x) (ex Z y)
  cl : IsClosed X
  lt : ∀ S : Submodule ℝ G, (∀ y ∈ X, ∀ v, ∃ s ∈ S, ⁅y, v - s⁆ = 0) →
    (∀ y ∈ X, ∀ O ∈ 𝓝 (0 : G), ∀ᶠ x in 𝓝[X] y, ∃ Z ∈ S, Z ∈ O ∧ x = ex Z y) ∧
    ∀ q : G → Prop, (∀ x ∈ X, ∀ Z ∈ S, q x → q (ex Z x)) → ∀ x ∈ X, ∀ y ∈ X, q x → q y

variable {θ ex : G → G →ₗ[ℝ] G} {X : Set G} {p : G → ∀ r, (Fin r → G) → Prop} {T : G → G → G → Prop}
  {W : ℤ → Submodule ℝ G} {y E w N Z : G}
namespace BoundedArithmeticTheta
variable (M : BoundedArithmeticTheta κ θ ex X p T)
include M
theorem theta_ex_equivariant (Z y v : G) : θ (ex Z y) (ex Z v) = ex Z (θ y v) := by simp only [M.exists_rational_intertwiner_of_weight_vanishing, map_add, map_smul, M.lie]
theorem approximate_quadratic_form_invariant_1 (Z y u v : G) : ApproximateQuadraticForm κ (θ (ex Z y)) (ex Z u) (ex Z v) = ApproximateQuadraticForm κ (θ y) u v := by
  rw [LocalProjectiveCoordinates.quotient_mk_eq_of_eventually_eq, LocalProjectiveCoordinates.quotient_mk_eq_of_eventually_eq, M.theta_ex_equivariant, M.iso]
theorem exists_separating_vanishing_polynomial (v : G) : ex 0 v = v := by simpa using M.isolate_weight_component 0 0 v (by simp)
theorem analytic_over_ex_transfer (st : ∀ b, matrix_transform_compatible Z (W b)) {b : ℤ} {x : G} (h : x ∈ transfer_invariant_valuation_predicate W (θ y) b) : ex Z x ∈ transfer_invariant_valuation_predicate W (θ (ex Z y)) b :=
  ⟨M.iterated_ratio_analytic_criterion _ _ (st _) _ h.1, mem_comap.2 (M.theta_ex_equivariant Z y x ▸ M.iterated_ratio_analytic_criterion _ _ (st _) _ h.2)⟩
end BoundedArithmeticTheta

variable [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [T2Space G] [FiniteDimensional ℝ G]
theorem continuous_bilinear_diagonal (B : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) : Continuous fun v => B v v := by
  have : ∀ v, B v v = ∑ i, (finBasis ℝ G).coord i v * B (finBasis ℝ G i) v := fun v => by
    nth_rw 1 [← (finBasis ℝ G).sum_repr v]
    simp [-Basis.sum_repr]
  rw [funext this]
  exact continuous_finset_sum _ fun i _ => (LinearMap.continuous_of_finiteDimensional _).mul
    (LinearMap.continuous_of_finiteDimensional _)
theorem is_closed_uniformized_torsion_subgroup {θ : G →ₗ[ℝ] G} {c : ℝ} : IsClosed (uniformized_torsion_subgroup κ θ y w c) := by
  refine (ev w 2).closed_of_finiteDimensional.inter (s₂ := {N | ∀ u ∈ ev w 2, c * ApproximateQuadraticForm κ θ u u ≤ ScaledAdjointPair_1 κ θ y u N}) ?_
  simp only [Set.setOf_forall]
  exact isClosed_biInter fun u _ => isClosed_le continuous_const (LinearMap.continuous_of_finiteDimensional _)
theorem eventually_mem_torsion_at_zero {θ : G →ₗ[ℝ] G} {p : ∀ r, (Fin r → G) → Prop} (P : CentralFixedElement κ θ y p) {c : ℝ} (c0 : 0 < c)
    (h : N ∈ uniformized_torsion_subgroup κ θ y w c) : ∀ᶠ N' in 𝓝 N, N' ∈ ev w 2 → N' ∈ uniformized_torsion_subgroup κ θ y w 0 := by
  have : Continuous fun N' => 16 * (ApproximateQuadraticForm κ θ (N' - N) (N' - N) * ApproximateQuadraticForm κ θ y y) :=
    continuous_const.mul (((continuous_bilinear_diagonal _).comp (continuous_sub_right N)).mul continuous_const)
  filter_upwards [(this.tendsto' N 0 (by simp)).eventually_lt_const (pow_pos c0 2)] with N' d m
  exact torsion_mem_at_zero P.toLocalProjectiveCoordinates (half_pos c0).le (torsion_bound_half P c0 h m d)

namespace BoundedArithmeticTheta
variable (M : BoundedArithmeticTheta κ θ ex X p T) (hy : y ∈ X) (PeriodUniformization : IndicatorDecomposition (θ y) y E w)
include M hy PeriodUniformization
theorem con_100 (st : matrix_transform_compatible Z (ev w 2)) (h : N ∈ uniformized_torsion_subgroup κ (θ y) y w 0) : ex Z N ∈ uniformized_torsion_subgroup κ (θ y) y w 0 := by
  have P := M.minimal_prime_eq_ker_aeval y hy
  have st' : ∀ t : ℝ, ∀ v ∈ ev w 2, ex (t • Z) v ∈ ev w 2 := fun t => M.iterated_ratio_analytic_criterion _ _ fun v m => by
    rw [smul_lie]
    exact smul_mem _ _ (st v m)
  have k : ∀ N c, 0 < c → N ∈ uniformized_torsion_subgroup κ (θ y) y w c → ex Z N ∈ uniformized_torsion_subgroup κ (θ y) y w 0 := fun N c c0 h => by
    have matrix_reduction_of_auxiliary_bounds : Continuous fun t : ℝ => ex (t • Z) N := (M.cont N).comp (continuous_id.smul continuous_const)
    have : IsClopen {t : ℝ | ex (t • Z) N ∈ uniformized_torsion_subgroup κ (θ y) y w 0} := ⟨is_closed_uniformized_torsion_subgroup.preimage matrix_reduction_of_auxiliary_bounds, isOpen_iff_mem_nhds.2 fun t ht => by
      obtain ⟨c', c1, k⟩ := PeriodUniformization.paired_bounds_of_parity_reduction P ht fun u m => by
        obtain ⟨v, q⟩ := PeriodUniformization.sec_103 P c0 h _ (st' (-t) u m)
        exact ⟨ex (t • Z) v, by rw [← M.lie, ← M.lie, ← q, neg_smul, M.inv]⟩
      exact ((matrix_reduction_of_auxiliary_bounds.tendsto t).eventually (eventually_mem_torsion_at_zero P c1 k)).mono fun t' q => q (st' _ _ h.1)⟩
    simpa using (this.eq_univ ⟨0, by simpa [M.exists_separating_vanishing_polynomial] using torsion_mem_at_zero P.toLocalProjectiveCoordinates c0.le h⟩).ge (Set.mem_univ 1)
  have matrix_reduction_of_auxiliary_bounds : Continuous fun s : ℝ => ex Z (N + s • (-2 : ℝ) • E) := (LinearMap.continuous_of_finiteDimensional _).comp
    (continuous_const.add (continuous_id.smul continuous_const))
  exact is_closed_uniformized_torsion_subgroup.mem_of_tendsto (b := 𝓝[>] 0) ((matrix_reduction_of_auxiliary_bounds.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun s (q : 0 < s) => k _ _ (by positivity) (torsion_bound_add_smul h (PeriodUniformization.exists_adjoin_coeffs_of_valuation_cover P) q.le))

theorem lie_word_functional_of_index_bounds (F : BoundedLieFiltration W) (D : Dual κ W) (st : ∀ z ∈ W 0, matrix_transform_compatible z (ev w 2)) : ∃ B, ∀ x ∈ X, ∀ N ∈ uniformized_torsion_subgroup κ (θ y) y w 0,
    ∃ y', T N x y' ∧ ApproximateQuadraticForm κ (θ x) (y' + (2 : ℝ)⁻¹ • N) (y' + (2 : ℝ)⁻¹ • N) ≤ B := by
  have P := M.minimal_prime_eq_ker_aeval y hy
  refine ⟨2 * ApproximateQuadraticForm κ (θ y) (y - θ y E) (y - θ y E) + 2 * ApproximateQuadraticForm κ (θ y) E E, fun x hx =>
    (M.lt (W 0) fun y h => exists_adjoint_orbit_coordinates (M.minimal_prime_eq_ker_aeval y h) F D).2 (fun x => ∀ N ∈ uniformized_torsion_subgroup κ (θ y) y w 0, ∃ y', T N x y' ∧
      ApproximateQuadraticForm κ (θ x) (y' + (2 : ℝ)⁻¹ • N) (y' + (2 : ℝ)⁻¹ • N) ≤ _) (fun x _ Z m h N k => ?_) y hy x hx fun N k => ?_⟩
  · obtain ⟨y', a, b⟩ := h _ (M.con_100 hy PeriodUniformization (st _ (neg_mem m)) k)
    have := M.eventually_analytic_orbit_relation Z _ _ _ a
    rw [← M.approximate_quadratic_form_invariant_1 Z, map_add (ex Z), map_smul (ex Z)] at b
    rw [M.inv] at this b
    exact ⟨_, this, b⟩
  · obtain ⟨r, e, t, valuation_bound_polynomial_eval, -, a1, a2, a3, -, -, le_one_sub_inv_mul⟩ := PeriodUniformization.split P le_rfl k
    refine ⟨_, a3 ▸ M.scale_dominates_trace_sum_mul y hy r e t valuation_bound_polynomial_eval fun i => by linarith [(a1 i).1], ?_⟩
    have : y + ∑ i, ((t i - 1) • e i + ((t i)⁻¹ - 1) • θ y (e i)) + (2 : ℝ)⁻¹ • N =
        y - θ y E + θ y (∑ k, (t k)⁻¹ • e k) := by
      rw [a3, a2, map_sum, map_sum, Finset.smul_sum, add_assoc, sub_add, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [map_smul]; module)
    rw [this]
    rw [← P.approximate_quadratic_form_invariant] at le_one_sub_inv_mul
    generalize θ y (∑ k, (t k)⁻¹ • e k) = v at le_one_sub_inv_mul ⊢
    generalize y - θ y E = u
    have := P.dot_mul_vec_nonneg_of_mem (u - v)
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at this ⊢
    linarith
end BoundedArithmeticTheta

end finite_scale_index.N.A
