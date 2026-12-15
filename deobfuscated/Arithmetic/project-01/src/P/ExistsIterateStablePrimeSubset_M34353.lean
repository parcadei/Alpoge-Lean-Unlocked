import P.ArithmeticFunctionFamily_M32806
set_option autoImplicit false

noncomputable section
namespace UniformBounds_1.IntegralFieldExtensions_3
open GT ValuedFieldExtensions_6 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J
open IntermediateField (adjoin adjoin_le_iff subset_adjoin)
open Submodule (span)
open Set (range range_subset_iff)
open MvPolynomial (aeval X restrictTotalDegree mem_restrictTotalDegree)
variable {k K ι : Type} [Field k] [Field K] [Algebra k K]

theorem uniform_points_of_polynomial_relations (ξ : ι → K) (c : ℕ) : ∀ x ∈ span k (insert 1 (range ξ)) ^ c, ∃ P : MvPolynomial ι k, P.totalDegree ≤ c ∧ aeval ξ P = x := by
  have key : ∀ n, ∃ M : Submodule k K, ∀ x, x ∈ M ↔ ∃ P : MvPolynomial ι k, P.totalDegree ≤ n ∧ aeval ξ P = x := fun n =>
    ⟨(restrictTotalDegree ι k n).map (aeval ξ).toLinearMap, fun x => by simp [Submodule.mem_map, mem_restrictTotalDegree]⟩
  choose M hM using key
  have one : span k (insert 1 (range ξ)) ≤ M 1 := Submodule.span_le.2 (Set.insert_subset ((hM 1 _).2 ⟨1, by simp, map_one _⟩)
    (range_subset_iff.2 fun i => (hM 1 _).2 ⟨X i, by simp, MvPolynomial.aeval_X _ _⟩))
  suffices span k (insert 1 (range ξ)) ^ c ≤ M c from fun x hx => (hM c x).1 (this hx)
  induction c with
  | zero => rw [pow_zero]; exact Submodule.one_le.2 ((hM 0 _).2 ⟨1, by simp, map_one _⟩)
  | succ c ih =>
    rw [pow_succ]
    refine Submodule.mul_le.2 fun a ha b hb => ?_
    obtain ⟨P, p, rfl⟩ := (hM _ _).1 (ih ha)
    obtain ⟨Q, q, rfl⟩ := (hM _ _).1 (one hb)
    exact (hM _ _).2 ⟨P * Q, (MvPolynomial.totalDegree_mul P Q).trans (add_le_add p q), map_mul _ _ _⟩

theorem exists_finite_bihomogeneous_relations [Finite ι] (ξ : ι → K) (W : IntermediateField k K) (R : W → Prop)
    (sum_vanishes_iff_on_uniqueness_sets : adjoin k {a : W | ∃ g g', R g ∧ R g' ∧ a = g / g'} = ⊤) (ne : W ≠ ⊥) {d : K} (d0 : d ≠ 0) {c B : ℕ}
    (h : ∀ g, R g → ∃ P : MvPolynomial ι k, P.totalDegree ≤ c ∧ aeval ξ P = d * g) (hB : Module.finrank k (restrictTotalDegree ι k c) ≤ B) :
    ∃ (a : Fin B → MvPolynomial ι k) (b : MvPolynomial ι k), (∀ i, (a i).totalDegree ≤ c) ∧ b.totalDegree ≤ c ∧
      W = adjoin k (range fun i => aeval ξ (a i) / aeval ξ b) := by
  have gen : ∀ W' : IntermediateField k K, (∀ g g', R g → R g' → (g : K) / g' ∈ W') → W ≤ W' := fun W' hW x hx => by
    have : adjoin k {a : W | ∃ g g', R g ∧ R g' ∧ a = g / g'} ≤ W'.comap W.val := adjoin_le_iff.2 (by
      rintro _ ⟨g, g', r, r', rfl⟩
      exact hW g g' r r')
    rw [sum_vanishes_iff_on_uniqueness_sets] at this
    exact this (IntermediateField.mem_top (x := (⟨x, hx⟩ : W)))
  obtain ⟨g₀, r₀, n₀⟩ : ∃ g₀, R g₀ ∧ (g₀ : K) ≠ 0 := by
    by_contra! e
    exact ne (le_bot_iff.1 (gen ⊥ fun g g' r _ => by rw [e g r, zero_div]; exact zero_mem _))
  obtain ⟨b, evr_100, blm_100⟩ := h g₀ r₀
  obtain ⟨ψ, hψ⟩ : ∃ ψ : restrictTotalDegree ι k c →ₗ[k] K, ∀ P, ψ P = aeval ξ P.1 / aeval ξ b :=
    ⟨LinearMap.mulRight k (aeval ξ b)⁻¹ ∘ₗ (aeval ξ).toLinearMap ∘ₗ (restrictTotalDegree ι k c).subtype, fun P => (div_eq_mul_inv _ _).symm⟩
  obtain ⟨T, hT⟩ : ∃ T : Submodule k (restrictTotalDegree ι k c), ∀ P, P ∈ T ↔ ψ P ∈ W :=
    ⟨(Subalgebra.toSubmodule W.toSubalgebra).comap ψ, fun _ => Iff.rfl⟩
  have β := Module.finBasis k T
  have le : Module.finrank k T ≤ B := (Submodule.finrank_le T).trans hB
  obtain ⟨s, hs⟩ : ∃ s : Fin B → T, ∀ j, ∃ i, s i = β j :=
    ⟨fun i => if h : i.1 < Module.finrank k T then β ⟨i, h⟩ else 0, fun j => ⟨⟨j, j.2.trans_le le⟩, dite_eq_left j.2⟩⟩
  refine ⟨fun i => (s i).1.1, b, fun i => (mem_restrictTotalDegree _ _ _).1 (s i).1.2, evr_100, le_antisymm (gen _ fun g g' r r' => ?_)
    (adjoin_le_iff.2 (range_subset_iff.2 fun i => by rw [← hψ]; exact (hT _).1 (s i).2))⟩
  have q : ∀ t : T, ψ t.1 ∈ adjoin k (range fun i => aeval ξ (s i).1.1 / aeval ξ b) := fun t => by
    have := congrArg (ψ ∘ₗ T.subtype) (β.sum_repr t)
    rw [map_sum] at this
    rw [show ψ t.1 = _ from this.symm]
    refine sum_mem fun j _ => ?_
    rw [map_smul]
    obtain ⟨i, hi⟩ := hs j
    refine IntermediateField.smul_mem _ (subset_adjoin _ _ (Set.mem_range.2 ⟨i, ?_⟩))
    rw [← hi]
    exact (hψ _).symm
  have q' : ∀ g, R g → (g : K) / g₀ ∈ adjoin k (range fun i => aeval ξ (s i).1.1 / aeval ξ b) := fun g r => by
    obtain ⟨P, p1, p2⟩ := h g r
    have e : ψ ⟨P, (mem_restrictTotalDegree _ _ _).2 p1⟩ = g / g₀ := (hψ _).trans (by
      show aeval ξ P / _ = _
      rw [p2, blm_100, mul_div_mul_left _ _ d0])
    rw [← e]
    exact q ⟨_, (hT _).2 (by rw [e]; exact div_mem g.2 g₀.2)⟩
  rw [← div_div_div_cancel_right₀ n₀ (g : K) g']
  exact div_mem (q' g r) (q' g' r')

theorem flat_condition_transpose (O : ValuationSubring K) (x : K) {γ : O.ValueGroup} (h1 : 1 ≤ γ) (hx : O.valuation x ≤ γ) :
    ∃ η c : K, η ∈ O ∧ 1 ≤ γ ^ 2 * O.valuation c ∧ ∀ δ : Derivation k K K, δ η = c * δ x := by
  by_cases h : x ∈ O
  · exact ⟨x, 1, h, by rw [map_one, mul_one]; exact one_le_pow_of_one_le' h1 2, fun δ => (one_mul _).symm⟩
  · have x0 : x ≠ 0 := fun e => h (by rw [e]; exact O.zero_mem)
    refine ⟨x⁻¹, -x⁻¹ ^ 2, (O.mem_or_inv_mem x).resolve_left h, ?_, fun δ => δ.leibniz_inv x⟩
    rw [Valuation.map_neg, map_pow, ← mul_pow]
    refine one_le_pow_of_one_le' ?_ 2
    calc 1 = O.valuation x * O.valuation x⁻¹ := by rw [← map_mul, mul_inv_cancel₀ x0, map_one]
      _ ≤ _ := mul_le_mul' hx le_rfl

theorem transcendence_basis_tower {s : Set K} (f : s.Finite) (h : adjoin k s = ⊤) : ∃ (I : Type) (_ : Fintype I) (x : I → K), (∀ i, x i ∈ s) ∧ IsTranscendenceBasis k x := by
  have : Algebra.IsAlgebraic (Algebra.adjoin k s) K := IntermediateField.isAlgebraic_adjoin_iff_top.1
    ⟨fun x => isAlgebraic_algebraMap (⟨x, by rw [h]; exact IntermediateField.mem_top⟩ : adjoin k s)⟩
  obtain ⟨t, a, b⟩ := exists_isTranscendenceBasis_subset (R := k) s
  exact ⟨t, (f.subset a).fintype, _, fun i => a i.2, b⟩

theorem pull (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) [CharZero k] {W : Type} [Field W] [Algebra k W] [Algebra W K] [IsScalarTower k W K]
    (exists_monic_division_degree_bound : ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ a, algebraMap W K a ∈ O) ∨ IsDiscreteValuationRing (O.comap (algebraMap W K)))
    {N n : ℕ} (ξ : Fin N → K) (sum_vanishes_iff_on_uniqueness_sets : adjoin k (range ξ) = ⊤) {z : Fin n → W} {D : Fin n → Derivation k W W} (tb : IsTranscendenceBasis k z)
    (mollify_support_and_fderiv : (Matrix.of fun i j => D i (z j)) = 1) : n ≤ N ∧ ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (y : σ → K) (E : σ → Derivation k K K) (φ : K),
      OrthogonalTripotentDecomposition y E ∧ range y ⊆ range ξ ∧ φ ≠ 0 ∧ ∀ m g, Regular_1 D m g → PairedRepresentationBounds E m (fun O => ht ξ O ^ (2 * N * m)) (φ ^ m * algebraMap W K g) := by
  classical
  have du : ∀ a b, D a (z b) = if a = b then 1 else 0 := fun a b => congrFun (congrFun mollify_support_and_fderiv a) b
  have fg : extension_valuation_condition k K := by
    show IntermediateField.FG _
    rw [← sum_vanishes_iff_on_uniqueness_sets]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range ξ)
  have exists_ring_maps_with_nilpotent_images : adjoin W (range ξ) = ⊤ := eq_top_iff.2 fun x _ =>
    (show adjoin k (range ξ) ≤ (adjoin W (range ξ)).restrictScalars k from adjoin_le_iff.2 (subset_adjoin W _)) (by rw [sum_vanishes_iff_on_uniqueness_sets]; exact IntermediateField.mem_top)
  obtain ⟨I, _, x, hI, joint_relation_ideal⟩ := transcendence_basis_tower (Set.finite_range ξ) exists_ring_maps_with_nilpotent_images
  obtain ⟨t, -, y, blo_104, evaluate_at⟩ := transcendence_basis_tower (Set.finite_range ξ) sum_vanishes_iff_on_uniqueness_sets
  have exists_approximation_of_norm_lt := tb.sumElim_comp joint_relation_ideal
  obtain ⟨e⟩ : Nonempty (I ⊕ Fin n ≃ t) := Cardinal.eq.1 (exists_approximation_of_norm_lt.cardinalMk_eq evaluate_at)
  obtain ⟨⟨E, hE, -⟩, -⟩ := exists_homogeneous_of_bounded_polynomial k K fg _ _ ((isTranscendenceBasis_equiv e).2 evaluate_at)
  obtain ⟨⟨θ, hθ, -⟩, ch⟩ := exists_homogeneous_of_bounded_polynomial k K fg _ _ exists_approximation_of_norm_lt
  obtain ⟨φ, base_change_morphism, cartier_operator_of_perfect_field⟩ : ∃ φ ≠ 0, ∀ u, eval_complexity_bound E u = φ * eval_complexity_bound θ u := ⟨_, (ch _ E hE).1, (ch _ E hE).2 θ hθ⟩
  clear ch
  have cd : Fintype.card I + n ≤ N := by
    choose f hf using fun s => blo_104 (e s)
    have := Fintype.card_le_of_injective f fun a b h => e.injective (evaluate_at.1.injective (by rw [← hf, ← hf, h]))
    rwa [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this
  refine ⟨by omega, I ⊕ Fin n, inferInstance, _, _, E, φ, hE, range_subset_iff.2 fun s => blo_104 (e s), base_change_morphism, fun m g r O o => ?_⟩
  obtain ⟨a, u, ha, hu, rfl⟩ : ∃ (a : W) (u : Fin n → W), algebraMap W K a ∈ O ∧ (∀ i, algebraMap W K (u i) ∈ O) ∧ g = a * eval_complexity_bound D u ^ m := by
    rcases (exists_monic_division_degree_bound O o.1).symm with h | h
    · obtain ⟨a, u, e⟩ := r _ h fun c => by
        show algebraMap W K _ ∈ O
        rw [← IsScalarTower.algebraMap_apply]
        exact o.2 c
      exact ⟨a, fun i => u i, a.2, fun i => (u i).2, e⟩
    · exact ⟨g, z, h g, fun i => h _, by rw [eval_complexity_bound, mollify_support_and_fderiv, Matrix.det_one, one_pow, mul_one]⟩
  have h0 : 1 ≤ ht ξ O := le_max_left _ _
  choose η c h1 h2 h3 using fun i : I => flat_condition_transpose (k := k) O (x i) h0 (by
    obtain ⟨l, hl⟩ := hI i
    rw [← hl]
    exact le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (ξ i)) (Finset.mem_univ l)))
  have dt : eval_complexity_bound θ (Sum.elim η (algebraMap W K ∘ u)) = (∏ i, c i) * algebraMap W K (eval_complexity_bound D u) := by
    have := tb.isAlgebraic_field
    have d1 : ∀ s (b : I), θ s (x b) = if s = .inl b then 1 else 0 := fun s b => hθ.dual s (.inl b)
    have d2 : ∀ s l, θ s (algebraMap W K (z l)) = if s = .inr l then 1 else 0 := fun s l => hθ.dual s (.inr l)
    have d3 : ∀ s b, θ s (algebraMap W K (u b)) = ∑ l, (if s = .inr l then 1 else 0) * algebraMap W K (D l (u b)) := fun s b =>
      (value_direct_sum_ge_log_card du (IsScalarTower.toAlgHom k W K) (θ s) (u b)).trans (Finset.sum_congr rfl fun l _ => by rw [← d2]; rfl)
    rw [eval_complexity_bound, eval_complexity_bound, RingHom.map_det, ← Matrix.det_diagonal, ← Matrix.det_fromBlocks_zero₂₁ _ 0]
    congr 1
    ext a b
    rcases a with a | a <;> rcases b with b | b
    · refine (h3 b _).trans ?_
      rw [d1]
      by_cases e : a = b <;> simp [e]
    · exact (d3 _ b).trans (by simp)
    · refine (h3 b _).trans ?_
      rw [d1]
      simp
    · exact (d3 _ b).trans (by simp)
  have p : 1 ≤ ht ξ O ^ (2 * N) * O.valuation (∏ i, c i) :=
    calc 1 ≤ ∏ i : I, (ht ξ O ^ 2 * O.valuation (c i)) := Finset.one_le_prod fun i _ => h2 i
      _ = ht ξ O ^ (2 * Fintype.card I) * O.valuation (∏ i, c i) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, map_prod, pow_mul, Finset.card_univ]
      _ ≤ _ := mul_le_mul' (pow_le_pow_right' h0 (by omega)) le_rfl
  have q := cartier_operator_of_perfect_field (Sum.elim η (algebraMap W K ∘ u))
  rw [dt] at q
  refine ⟨Sum.elim η (algebraMap W K ∘ u), Sum.rec h1 hu, ?_⟩
  show _ ≤ ht ξ O ^ (2 * N * m) * _
  rw [q, pow_mul, ← mul_pow]
  calc _ = O.valuation (algebraMap W K a) * (1 * (O.valuation φ * O.valuation (algebraMap W K (eval_complexity_bound D u)))) ^ m := by
        simp only [map_mul, map_pow, mul_pow, one_mul]
        rw [mul_left_comm]
    _ ≤ 1 * (ht ξ O ^ (2 * N) * O.valuation (∏ i, c i) * (O.valuation φ * O.valuation (algebraMap W K (eval_complexity_bound D u)))) ^ m :=
        mul_le_mul' ((O.valuation_le_one_iff _).2 ha) (pow_le_pow_left' (mul_le_mul' p le_rfl) m)
    _ = _ := by rw [one_mul, map_mul, map_mul, mul_assoc, mul_left_comm (O.valuation φ)]

theorem exists_field_model_of_ne_bot (ξ : ι → K) : ∃ (F : IntermediateField k K) (coordinate_values : ι → F), adjoin k (range coordinate_values) = ⊤ ∧ ∀ P : MvPolynomial ι k, ((aeval coordinate_values P : F) : K) = aeval ξ P := by
  obtain ⟨F, hF⟩ : ∃ F, F = adjoin k (range ξ) := ⟨_, rfl⟩
  obtain ⟨coordinate_values, h⟩ : ∃ coordinate_values : ι → F, algebraMap F K ∘ coordinate_values = ξ := ⟨fun i => ⟨ξ i, hF.ge (subset_adjoin _ _ (Set.mem_range_self i))⟩, rfl⟩
  refine ⟨F, coordinate_values, IntermediateField.lift_injective _ ?_, fun P => ?_⟩
  · rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    exact (congrArg (fun x => adjoin k (range x)) h).trans hF.symm
  · have := MvPolynomial.aeval_algebraMap_apply K coordinate_values P
    rw [h] at this
    exact this.symm

theorem exists_iterate_stable_prime_subset [IsAlgClosed k] : GeometricReductionHypotheses k K := fun a h => IntermediateField.mem_bot.2
  (minpoly.mem_range_of_degree_eq_one k a (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral)))

theorem opt [Fintype ι] {y : ι → K} (tb : IsTranscendenceBasis k y) (θ : K) {B : ℕ} (h : ∀ n (e : Fin n ≃ Option ι), ¬ AlgebraicIndependent k ((Option.elim · θ y) ∘ e) →
    ∃ P ≠ (0 : MvPolynomial (Fin n) k), P.totalDegree ≤ B ∧ aeval ((Option.elim · θ y) ∘ e) P = 0) :
    ∃ P ≠ (0 : MvPolynomial (Option ι) k), P.totalDegree ≤ B ∧ aeval (Option.elim · θ y) P = 0 := by
  have e := (Fintype.equivFin (Option ι)).symm
  obtain ⟨P, p0, p1, p2⟩ := h _ e fun a => (AlgebraicIndependent.option_iff.1 ((algebraicIndependent_equiv e).1 a)).2 (tb.isAlgebraic.1 θ)
  exact ⟨MvPolynomial.rename e P, fun z => p0 (MvPolynomial.rename_injective _ e.injective (z.trans (map_zero _).symm)),
    (MvPolynomial.totalDegree_rename_le _ _).trans p1, (MvPolynomial.aeval_rename _ _ _).trans p2⟩
end UniformBounds_1.IntegralFieldExtensions_3
