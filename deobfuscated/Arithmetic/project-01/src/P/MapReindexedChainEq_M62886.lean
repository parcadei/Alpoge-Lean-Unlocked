import P.IntegralThetaFamily_M09421
import P.GaloisOrbitSubmoduleBound_M27404
import P.NormalizedCoeffAutomorphism_M27027

namespace NumberFieldEmbeddings_1

open Eff_100 NumberField ComplexArithmetic.K is_dependent_over_set Matrix

variable {g k q n r s : ℕ} {F F' : V (Fin g) → ℂ}

section
variable {Γ : Subgroup (RingAut ℂ)} {X : ComplexTorusAction g k Γ} {σ : Γ} {a a' : auxiliary_index_type (Fin g)}

private theorem map_reindexed_chain_eq (hq : Even q) (h' : period_function_condition_1 X.Ω X.lattice q F')
    (c : galois_period_compatibility σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice) (h : TranslatedFrame (X.action σ) n a a') :
    σ.1 (F (chain_of_injective_reindexing a)) = F' (chain_of_injective_reindexing a') := by
  have n₁ : 2 * n ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := X.exists_finite_congruence_representatives_1 σ n₁ a
  obtain ⟨l, hl, rfl⟩ := h.difference_mem_of_theta_approx (hx.mono n₁ (dvd_mul_left _ _)) n₀
  obtain ⟨z, hz⟩ := X.exists_integer_substitution hl (h.nsmul_mem_of_mem_kernel n₀ ha)
  obtain ⟨q, rfl⟩ := hq
  rw [X.action_apply_reindexed h' c n₀ ha hx, ← congrFun (h'.2 _ (nsmul_mem hl n)) (chain_of_injective_reindexing a'), trdeg_of_independent_coordinate_polynomials, reindex_add, sym_reindex_eq_substitution, auxiliary_substitution_nsmul_left,
    ← substitution_smul_right, hz, AdjointGeneratingTriple.ex_eq_of_sub_even (t := 0) (q * z) (by push_cast; ring), AdjointGeneratingTriple.ex_zero_2, one_mul]

private theorem eq_zero_of_vanishing_on_lattice (hr : 2 ≤ r) (h : Continuous F)
    (z : ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → F (chain_of_injective_reindexing a) = 0) : F = 0 := by
  refine h.ext_on (s := {x | F x = 0}) (Metric.dense_iff.2 fun x ε ε₀ => ?_) continuous_zero fun _ => id
  have k₀ : (0 : ℝ) < k := Nat.cast_pos.2 X.ne_zero.bot_lt
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (k / ε) (Nat.one_lt_cast.2 hr : (1 : ℝ) < r)
  have m₀ : (0 : ℝ) < r ^ j := by positivity
  have key (y : ℝ) : dist ((r ^ j : ℝ)⁻¹ * (k * ⌊r ^ j / k * y⌋)) y < ε := by
    rw [dist_comm, Real.dist_eq, show y - _ = k / r ^ j * Int.fract (r ^ j / k * y) by rw [Int.fract]; field_simp,
      abs_of_nonneg (mul_nonneg (by positivity) (Int.fract_nonneg _))]
    exact (mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _)).trans ((div_lt_comm₀ ε₀ m₀).1 hj)
  refine ⟨_, ?_, z j (((r ^ j : ℕ) : ℚ)⁻¹ • k • lattice_pair_index_1 (fun i => ⌊r ^ j / k * x.1 i⌋, fun i => ⌊r ^ j / k * x.2 i⌋))
    (by rw [nsmul_inv_smul (by positivity)]; exact X.exponent _ (lattice_pair_index_mem _))⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  constructor <;> exact (dist_pi_lt_iff ε₀).2 fun i => by simpa [chain_of_injective_reindexing, lattice_pair_index_1] using key _

end

variable {K : Equ_100} [NumberField K] {e : Alg_100 →+* ℂ} {X : ComplexTorusAction g k (Eff_100.bou_100 (e '' K))} {p : ℕ} [Fact p.Prime]
  {ι : Alg_100 →+* PadicAlgCl p}

private theorem exists_period_function_family (s₀ : s ≠ 0) (hs : Even s) (cont : X.torus_embedding_condition e) {κ : ℂ} (infinite_place_bounds_1 : κ ≠ 0)
    (hκ : ∀ a, κ * EvenAutomorphicFunctionConditions X.Ω (chain_of_injective_reindexing a) ∈ (finite_place_subring ι).toSubring.map e) : ∃ (n : ℕ) (Φ : Fin n → V (Fin g) → ℂ),
      (∀ i, period_function_condition_1 X.Ω X.lattice (s ^ 2) (Φ i) ∧ (∀ σ, galois_period_compatibility σ.1 (X.action σ) (Φ i) (Φ i)) ∧
        ∀ a, Φ i (chain_of_injective_reindexing a) ∈ (finite_place_subring ι).toSubring.map e) ∧
      theta_function_space X.Ω X.lattice (s ^ 2) ≤ Submodule.span ℂ (Set.range Φ) := by
  classical
  obtain ⟨ρ, conj, map_aeval_eq_aeval_map_of_compatible⟩ := X.exists_equivariant_period_action s₀ hs
  obtain ⟨ε, hε⟩ := finite_place_sum.K.exists_algebraic_lift_ex e
  let G (b : {b : FiniteRelationWitnesses (Fin g) (s * k) // subgroup_level_condition X.lattice s (exists_coordinate_slice_degree_lt_three b)}) : theta_function_space X.Ω X.lattice (s ^ 2) :=
    κ • ⟨_, X.period_condition_torsion_translate hs b.2⟩
  have span : theta_function_space X.Ω X.lattice (s ^ 2) ≤ Submodule.span ℂ (Set.range fun b => (G b).1) := fun F h => by
    obtain ⟨c, c₀, rfl, -⟩ := X.exists_even_period_witnesses s₀ hs h
    refine sum_mem fun b _ => ?_
    by_cases d : subgroup_level_condition X.lattice s (exists_coordinate_slice_degree_lt_three b)
    · exact Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ infinite_place_bounds_1).1 (Submodule.subset_span ⟨⟨b, d⟩, rfl⟩))
    · rw [c₀ b d, zero_smul]
      exact zero_mem _
  have root (t : ℚ) : ε t ∈ finite_place_subring ι := ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (n := 2 * t.den) (by
    positivity)).1 (by
      rw [← norm_pow, ← map_pow, show ε t ^ _ = 1 from e.injective (by
        rw [map_pow, hε, map_one, ← zpow_natCast, ← ex_int_mul, AdjointGeneratingTriple.ex_eq_of_sub_even (t := 0) t.num (by
          push_cast
          rw [Rat.cast_def]
          field_simp
          ring), AdjointGeneratingTriple.ex_zero_2]), map_one, norm_one])).le
  choose y y₁ y₂ using fun b a => show (G b).1 (chain_of_injective_reindexing a) ∈ (finite_place_subring ι).toSubring.map e by
    convert mul_mem (show _ ∈ Subring.map e _ from ⟨_, root (auxiliary_polynomial_substitution_1 (exists_coordinate_slice_degree_lt_three b.1) (s • a)), rfl⟩) (hκ (s • a + exists_coordinate_slice_degree_lt_three b.1)) using 1
    rw [hε, mul_left_comm, reindex_add, ← Complex.ofReal_ratCast, ← sym_reindex_eq_substitution, reindex_nsmul_1]
    simp [G, exists_torsion_scalar_translate, trdeg_of_independent_coordinate_polynomials]
  have N₀ : s ^ 2 * k ^ 2 ≠ 0 := by have := X.ne_zero; positivity
  choose a a₁ a₂ using fun b => show ∃ a, (s ^ 2 * k ^ 2) • a ∈ X.lattice ∧ (G b).1 (chain_of_injective_reindexing a) ≠ 0 by
    by_contra! h
    exact smul_ne_zero infinite_place_bounds_1 (torsion_translate_ne_zero X.exi_130 s₀ _) (X.eq_zero_of_lattice_vanishing_1 s₀ hs (G b).2 h)
  obtain ⟨S, hS⟩ := cont (2 * (s ^ 2 * k ^ 2) ^ 2) (by positivity)
  let L := IntermediateField.adjoin ℚ (S ∪ Set.range fun b => y b (a b) : Set Alg_100)
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin fun x _ =>
    ((AlgebraicClosure.isAlgebraic ℚ).1 x).isIntegral
  have : NumberField L := {}
  obtain ⟨ω, low, orbit, fix⟩ := exists_bounded_orbit_generator (e.comp (algebraMap L Alg_100)) (le_max_left _ _) (le_max_right _ _)
  obtain ⟨m, -, t, ht⟩ := exists_action_extension (Γ := Eff_100.bou_100 (e '' K))
    ((Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans orbit)
  replace ht := fun b => ht _ (fun σ => ρ σ) (fun σ τ w => by rw [map_mul]; rfl) map_aeval_eq_aeval_map_of_compatible (G b) fun σ h => by
    have exists_intertwining_endomorphism := hS σ fun z m => fix _ h ⟨z, IntermediateField.subset_adjoin _ _ (.inl m)⟩
    obtain ⟨d, -, hd⟩ := X.even_torsion_translate_relation s₀ hs exists_intertwining_endomorphism
    have q : ρ σ (G b) = (σ.1 κ * d / κ) • G b := Subtype.ext (X.field_eq_of_generators (ρ σ (G b)).2
      ((σ.1 κ * d / κ) • G b).2 (conj σ _) (by simpa [G, smul_smul, infinite_place_bounds_1] using (hd _ b.2).smul κ))
    have v := X.action_apply_reindexed (ρ σ (G b)).2 (conj σ _) N₀ (a₁ b) (exists_intertwining_endomorphism _ (by
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq (_ * _), ← mul_assoc, mul_nsmul,
        nsmul_inv_smul (by positivity)]
      exact a₁ b))
    have u : σ.1 (e (y b (a b))) = e (y b (a b)) :=
      fix _ h ⟨_, IntermediateField.subset_adjoin _ _ (.inr ⟨b, rfl⟩)⟩
    rw [y₂] at u
    rw [q, u] at v
    exact q.trans (by rw [(mul_eq_right₀ (a₂ b)).1 v.symm, one_smul])
  have scale (Ψ : theta_function_space X.Ω X.lattice (s ^ 2)) (h : ∀ a, IsAlgebraic ℚ (Ψ.1 (chain_of_injective_reindexing a))) :
      ∃ N : ℕ, N ≠ 0 ∧ ∀ a, N * Ψ.1 (chain_of_injective_reindexing a) ∈ (finite_place_subring ι).toSubring.map e := by
    choose z hz using fun a => exists_preimage_of_algebraic_1 e (h a)
    have : z ∈ Submodule.span Alg_100 (Set.range y) := by
      refine mem_104 e ?_
      rw [show e ∘ z = LinearMap.funLeft ℂ ℂ chain_of_injective_reindexing Ψ.1 from funext hz]
      refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (span Ψ.2))
      rintro _ ⟨b, rfl⟩
      exact Submodule.mem_comap.2 (Submodule.subset_span ⟨_, ⟨b, rfl⟩, funext (y₂ b)⟩)
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 this
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (∑ b, ‖ι (c b)‖) (int_106.Int_102.one_lt_exponent_1 (p := p))
    refine ⟨p ^ j, pow_ne_zero _ (Fact.out : p.Prime).ne_zero, fun a => ⟨(p ^ j : ℕ) * (∑ b, c b • y b) a, ?_, by
      rw [map_mul, map_natCast, hz]⟩⟩
    change _ ∈ finite_place_subring ι
    rw [Finset.sum_apply, Finset.mul_sum]
    refine sum_mem fun b _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    refine mul_mem (mem_finite_place_subring_iff.2 ?_) (y₁ b a)
    rw [map_mul, map_natCast, norm_mul, Nat.cast_pow, norm_pow, int_106.Int_102.padic_norm_prime, inv_pow,
      inv_mul_le_one₀ (pow_pos (one_pos.trans int_106.Int_102.one_lt_exponent_1) _)]
    exact (Finset.single_le_sum (fun b _ => norm_nonneg (ι (c b))) (Finset.mem_univ b)).trans hj.le
  choose N N₁ N₂ using fun x : _ × Fin m => scale (∑ j, (t j).1 ω ^ (x.2 : ℕ) • ρ (t j) (G x.1)) fun a' => by
    rw [Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun j _ =>
      ((low.map _).is_algebraic_of_null_ratios.pow _).mul ?_
    obtain ⟨n, n₀, h⟩ := X.exists_smul_mem_bounded_closure a'
    obtain ⟨u, u₁, finite_index_system_data⟩ := X.exists_translated_frame_preserving_torsion (t j) (n := 2 * n) (by positivity) a'
    rw [← X.action_apply_reindexed (ρ _ (G x.1)).2 (conj _ _) n₀ (finite_index_system_data n h) u₁, ← y₂]
    exact ((AlgebraicClosure.isAlgebraic ℚ).1 _).algHom ((t j).1.toRingHom.comp e).toRatAlgHom
  refine ⟨_, (fun x => ((N x : ℂ) • ∑ j, (t j).1 ω ^ (x.2 : ℕ) • ρ (t j) (G x.1)).1) ∘ (Fintype.equivFin _).symm,
    (Fintype.equivFin _).surjective.forall.2 fun x => ?_, span.trans (Submodule.span_le.2 ?_)⟩
  · rw [Function.comp_apply, Equiv.symm_apply_apply]
    refine ⟨Subtype.prop (p := (· ∈ theta_function_space X.Ω X.lattice (s ^ 2))) _, fun σ => ?_, N₂ x⟩
    convert conj σ _ using 2
    rw [map_aeval_eq_aeval_map_of_compatible, map_natCast]
    exact congrArg _ ((ht x.1).1 x.2 σ).symm
  rintro _ ⟨b, rfl⟩
  rw [(Fintype.equivFin _).symm.surjective.range_comp]
  refine Submodule.mem_comap (f := Submodule.subtype _).1 (Submodule.span_le.2 ?_ (ht b).2)
  rintro _ ⟨i, rfl⟩
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℂ).2 (N₁ (b, i)))).1
    (Submodule.mem_comap.2 (Submodule.subset_span ⟨(b, i), rfl⟩))

theorem number_field_descent_property : arithmetic_geometry_comparison := by
  rintro K _ e g k X w E r s π hr s₀ hs minimal_relation_of_independent_eval derivation_of_leibniz_1 cont ⟨κ, infinite_place_bounds_1, hκ⟩
  have r₀ (j) : r ^ j ≠ 0 := by positivity
  have lift (γ : compatible_group_actions K) : ∃ σ : Eff_100.bou_100 (e '' K), ∀ z, σ.1 (e z) = e (γ.1 z) :=
    (DualLieFrames.T.specialization_comparison e γ.1).elim fun σ h => ⟨⟨σ, by rintro _ ⟨x, m, rfl⟩; rw [h, γ.2 x m]⟩, h⟩
  have fix {d F} (hd : Even d) (h : period_function_condition_1 X.Ω X.lattice d F) (c : ∀ σ, galois_period_compatibility σ.1 (X.action σ) F F) {j a}
      (ha : r ^ j • a ∈ X.lattice) {z} (hz : F (chain_of_injective_reindexing a) = e z) (γ : compatible_group_actions K) (f : padic_automorphism_condition E.e 1 γ.1) : γ.1 z = z := by
    obtain ⟨σ, hσ⟩ := lift γ
    refine e.injective ((hσ z).symm.trans (hz ▸ map_reindexed_chain_eq hd h (c σ) (r₀ j) ha (derivation_of_leibniz_1 σ _ hσ f (j + j) _ ?_)))
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, pow_add, mul_nsmul, nsmul_inv_smul (r₀ j)]
  refine ⟨?_, fun d F hd h c j a ha z hz lt => ?_⟩
  · obtain ⟨n, Φ, hΦ, span⟩ := exists_period_function_family s₀ hs cont infinite_place_bounds_1 hκ
    have ev := hs.pow_of_ne_zero two_ne_zero
    choose v v₁ v₂ using fun (t : {a // ∃ j, r ^ j • a ∈ X.lattice}) i => (hΦ i).2.2 t
    obtain ⟨m, A, B, rat, back, dual⟩ := fixed_orbit_coordinate_condition E e v₁ (fun γ ⟨a, j, ha⟩ => by
      obtain ⟨σ, hσ⟩ := lift γ
      obtain ⟨a', h⟩ := X.exists_finite_congruence_representatives_1 σ (r₀ j) a
      exact ⟨⟨a', j, h.nsmul_mem_of_mem_kernel (r₀ j) ha⟩, funext fun i => e.injective (by
        rw [Function.comp_apply, ← hσ, v₂, v₂, map_reindexed_chain_eq ev (hΦ i).1 ((hΦ i).2.1 σ) (r₀ j) ha h])⟩)
      fun γ f t i => t.2.elim fun _ ha => fix ev (hΦ i).1 (hΦ i).2.1 ha (v₂ t i).symm γ f
    have form (l) : ∑ i, e (A l i) • Φ i ∈ theta_function_space X.Ω X.lattice (s ^ 2) :=
      sum_mem fun i _ => Submodule.smul_mem _ _ (hΦ i).1
    have val (l t) : e ((A *ᵥ v t) l) = (∑ i, e (A l i) • Φ i) (chain_of_injective_reindexing t) := by simp [mulVec, dotProduct, v₂]
    refine ⟨m, _, ⟨form, fun l j a ha => ⟨_, (back ⟨a, j, ha⟩).2 l, val _ _⟩, fun F h => ?_⟩, fun σ l =>
      Finset.sum_induction _ (fun F => galois_period_compatibility σ.1 (X.action σ) F F) (fun _ _ => .add)
        (fun _ => ⟨1, one_ne_zero, fun _ _ => map_zero _⟩) fun i _ => ?_⟩
    · generalize hψ : (fun l => ∑ i, e (A l i) • Φ i) = ψ
      simp only [congrFun hψ] at form val ⊢
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ (v := ψ)).1 (Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun l => e (B i l), sub_eq_zero.1
          (eq_zero_of_vanishing_on_lattice (X := X) hr (sub_mem (sum_mem fun l _ => Submodule.smul_mem _ _ (form l))
            (show _ ∈ theta_function_space _ _ _ from (hΦ i).1)).1.continuous_of_power_perturbation_bound fun j a ha => ?_)⟩
        rw [Pi.sub_apply, ← v₂ ⟨a, j, ha⟩, ← (back _).1, mulVec, dotProduct, map_sum]
        simp [val]) (span h))
      exact ⟨c, rfl, fun q => dual c fun t => t.2.elim fun j ha => by
        simpa only [dotProduct, Function.comp, val, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using q j _ ha⟩
    · simpa only [σ.2 _ ⟨_, rat l i, rfl⟩] using ((hΦ i).2.1 σ).smul (e (A l i))
  obtain ⟨u, hu⟩ := int_106.Int_102.base_intermediate_field K E.p E.e z (fix hd h c ha hz)
  have val {a : K} : a ∈ localRing_1 w ↔ ‖E.e a‖ ≤ 1 := PairedCoreHypotheses.integral_polynomial_hypothesis.valuation_aeval_le ⟨E.p, E.e, E.above⟩
  obtain ⟨b, hb⟩ : (show localRing_1 w from π) ∣ ⟨u, val.2 (hu ▸ lt.le)⟩ := by
    rw [← Ideal.mem_span_singleton, ← Irreducible.maximalIdeal_eq (R := localRing_1 w) minimal_relation_of_independent_eval]
    refine fun q => q.exists_right_inv.elim fun b hb => (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) lt
      (val.1 b.2)).ne ?_
    rw [hu, ← norm_mul, ← map_mul, show (u : Alg_100) * _ = 1 from congrArg (fun x : localRing_1 w => ((x : K) : Alg_100)) hb,
      map_one, norm_one]
  refine ⟨z / (π : K), mem_finite_place_subring_iff.2 ?_, by rw [map_div₀, hz]⟩
  rw [map_div₀, norm_div, hu, show (u : Alg_100) = (π : K) * (b : K) from congrArg (fun x : localRing_1 w => ((x : K) : Alg_100)) hb,
    map_mul, norm_mul]
  exact div_le_one_of_le₀ (mul_le_of_le_one_right (norm_nonneg _) (val.1 b.2)) (norm_nonneg _)

end NumberFieldEmbeddings_1
