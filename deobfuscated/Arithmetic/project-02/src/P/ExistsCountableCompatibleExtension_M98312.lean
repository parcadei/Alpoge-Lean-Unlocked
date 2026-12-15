import P.ConeConditionOfPrimeWindows_M62302
import P.MatrixBoundsOfEntrywiseApprox_M21272
import P.TransferOfSurjectiveReindexing_M64501

noncomputable section
namespace w_arith.UniformTestBounds.ValuationExtension_12
open has_bounded_polynomial_representation.V IsLocalRing Polynomial IntermediateField Module Filter
open scoped Classical Polynomial.Bivariate

variable {k K : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [IsAlgClosed K] [CharZero K] {g m N : ℕ}

variable (g N) in
def AuxiliaryPolynomialBounds (T : Set (Moc_100 m)) (G : k[X][Y]) (a b : Fin m → k) : Prop := ∀ (M : Type) [Field M] [Algebra k M] [Mie_100 k M]
  (P : Fin m → PadicComplexValuation k M) (x y : M), prime_matrix_condition_of_siegel_geometry k M = g → Function.Injective P → IntegralProjectiveFamily N P x y G a b →
    ∃ σ ∈ T, σ.BaseChangeCompatibility k (Set.range fun j => (P j).1.valuationSubring)

variable (h : GaloisReductionHypotheses)
include h

omit [IsAlgClosed K] [CharZero K] in
theorem exists_countable_compatible_extension (A : Subring K) (ψ : A →+* k) : ∃ (W : ValuationSubring K) (e : A ≤ W.toSubring) (ψ' : W →+* k),
    (∀ a : A, ψ' ⟨a, e a.2⟩ = ψ a) ∧ (∀ q : ℚ, (q : K) ∈ W) ∧ ∀ σ : A, ψ σ ≠ 0 → (σ : K)⁻¹ ∈ W := by
  obtain ⟨W, e, ψ', h1, h2⟩ := (h.hypersurface_valuation_condition_4 K).1 A k ψ
  have u : ∀ σ : A, ψ σ ≠ 0 → (σ : K)⁻¹ ∈ W := fun σ s => by
    rw [← h1, Ne, h2, not_lt] at s
    rw [← W.valuation_le_one_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ s
  refine ⟨W, e, ψ', h1, fun q => ?_, u⟩
  rw [Rat.cast_def, div_eq_mul_inv]
  exact mul_mem (intCast_mem W _) (by simpa using u q.den (by simp))

variable {L M : Type} [Field L] [Algebra K L] [Mie_100 K L] [Field M] [Algebra k M] [Mie_100 k M] {x y : L} {x' y' : M}
  {P : Fin m → PadicComplexValuation k M}

theorem reduce {A : Subring K} {ψ : A →+* k} (hψ : Function.Surjective ψ) {G : A[X][Y]} (local_congruence_of_intertwining : G.Monic)
    (tr : Transcendental K x) (top : K⟮x, y⟯ = ⊤) (root : aevalAeval x y (G.map (mapRingHom A.subtype)) = 0)
    {a b : Fin m → k} (μ : IntegralProjectiveFamily N P x' y' (G.map (mapRingHom ψ)) a b) : prime_matrix_condition_of_siegel_geometry k M ≤ prime_matrix_condition_of_siegel_geometry K L ∧
    G.natDegree = finrank K⟮x⟯ L ∧ ∃ (W : ValuationSubring K) (V : ValuationExtensionWithFrame L W) (e : ResidueField W ≃+* k)
    (e' : V.extended_coordinate_values ≃+* M),
    A ≤ W.toSubring ∧ (∀ q : ℚ, (q : K) ∈ W) ∧ (∀ σ : A, ψ σ ≠ 0 → (σ : K)⁻¹ ∈ W) ∧ exists_bounded_irreducible_cover W x = {V} ∧
    (∀ a, e' (algebraMap _ _ a) = algebraMap k M (e a)) ∧ ∀ c : A,
      e' (V.dist_le_of_rare_residue_error (x - algebraMap K L c)) = x' - algebraMap k M (ψ c) ∧
      e' (V.dist_le_of_rare_residue_error (y - algebraMap K L c)) = y' - algebraMap k M (ψ c) := by
  obtain ⟨W, le, ψ', h1, hq, u⟩ := exists_countable_compatible_extension h A ψ
  let i : A →+* W := A.subtype.codRestrict W fun a => le a.2
  have c : ψ'.comp i = ψ := RingHom.ext h1
  have dg : (G.map (mapRingHom i)).natDegree = G.natDegree := local_congruence_of_intertwining.natDegree_map _
  obtain ⟨r, V, e, e', hV, hy, ex, specialize_coefficients, he, lie_bracket_eq_zero_of_ne, hd⟩ := h.reduce K L W hq k M ψ' x y (G.map (mapRingHom i)) x' y'
    (.of_comp (g := i) (by rw [← c] at hψ; exact hψ)) tr (local_congruence_of_intertwining.map _) top
    (by rw [aeval_aeval_map, partial_specialization_map]; rw [aeval_aeval_map] at root; exact root) μ.tr μ.top
    (by rw [dg, ← μ.degree, local_congruence_of_intertwining.natDegree_map])
    (by rw [aeval_aeval_map, partial_specialization_map, RingHom.comp_assoc, c, ← aeval_aeval_map]; exact μ.root)
  have hx : x ∈ V.V := (show V ∈ exists_bounded_irreducible_cover W x by simp [hV]).1
  refine ⟨r, dg ▸ hd, W, V, e, e', le, hq, u, hV, lie_bracket_eq_zero_of_ne, fun t => ?_⟩
  have m : algebraMap K L t ∈ V.V := (V.above _).2 (le t.2)
  have : e' (V.dist_le_of_rare_residue_error (algebraMap K L t)) = algebraMap k M (ψ t) := by
    rw [← h1, ← he, ← lie_bracket_eq_zero_of_ne, ← V.map_algebra_map_eq_algebra_map_residue]
  rw [V.red_sub hx m, V.red_sub hy m, map_sub, map_sub, ex, specialize_coefficients, this]
  exact ⟨rfl, rfl⟩

omit [IsAlgClosed k] [CharZero k] [Mie_100 k M] in
theorem valuation_chart_of_transcendental {W : ValuationSubring K} (hq : ∀ q : ℚ, (q : K) ∈ W) {f : L} (tr : Transcendental K f) {V : ValuationExtensionWithFrame L W}
    (hV : exists_bounded_irreducible_cover W f = {V}) (e : ResidueField W ≃+* k) (e' : V.extended_coordinate_values ≃+* M)
    (he : ∀ a, e' (algebraMap _ _ a) = algebraMap k M (e a)) (Q : Fin m → PadicComplexValuation K L) (u v : Fin m → L)
    (hu : ∀ j, u j ∈ exists_column_choice_for_det_product W f (exists_etale_factorization_1 W (Q j)) ∧ (Q j).1 (u j) < 1)
    (wed_100 : ∀ j, v j ∈ exists_column_choice_for_det_product W f (exists_etale_factorization_1 W (Q j)) ∧ (Q j).1 (v j) < 1)
    (hP : ∀ j (P' : PadicComplexValuation k M), P'.1 (e' (V.dist_le_of_rare_residue_error (u j))) < 1 → P'.1 (e' (V.dist_le_of_rare_residue_error (v j))) < 1 → P' = P j)
    (O : ValuationSubring M) : O ∈ Set.range (fun j => (P j).1.valuationSubring) ↔ O.comap e'.toRingHom ∈
      {O | ∃ j P, O = P.1.valuationSubring ∧ PolynomialIdentityWitness.exists_column_choice_for_det_product ⟨V, P⟩ f = exists_column_choice_for_det_product W f (exists_etale_factorization_1 W (Q j))} := by
  obtain ⟨-, -, -, b, s⟩ := h.basic K L W hq
  have small : ∀ j p z, PolynomialIdentityWitness.exists_column_choice_for_det_product ⟨V, p⟩ f = exists_column_choice_for_det_product W f (exists_etale_factorization_1 W (Q j)) → z ∈ exists_column_choice_for_det_product W f (exists_etale_factorization_1 W (Q j)) ∧ (Q j).1 z < 1 →
      (transport_valuation e e' he p).1 (e' (V.dist_le_of_rare_residue_error z)) < 1 := fun j p z l hz => by
    rw [transport_valuation_apply]
    refine (((b ⟨V, p⟩).2 z).2.2.1 ((((h.integral_valuation_test K L W hq f tr _ (s (Q j)).1).2.2.2.2.2.2.2.1 _ (b _).1).1 l.symm z
      hz.1).2 (((s (Q j)).2 z).2.2.2 ⟨hz.2.le, ?_⟩))).2
    rw [((Q j).ev_eq_zero_iff_valuation_lt_one hz.2.le).2 hz.2]; simp
  have key : ∀ j p, PolynomialIdentityWitness.exists_column_choice_for_det_product ⟨V, p⟩ f = exists_column_choice_for_det_product W f (exists_etale_factorization_1 W (Q j)) → ∀ z, (P j).1 (e' z) = p.1 z := fun j p l z => by
    rw [← hP j _ (small j p _ l (hu j)) (small j p _ l (wed_100 j)), transport_valuation_apply]
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨⟨V', p⟩, m, l⟩ := (h.uniform_test_bound K L W hq f tr _ (s (Q j)).1 ((s (Q j)).2 f).1).1
    obtain rfl : V' = V := by simpa [hV] using m
    exact ⟨j, p, SetLike.ext fun z => by rw [Valuation.mem_valuationSubring_iff, ← key j p l]; rfl, l⟩
  · rintro ⟨j, p, eq, l⟩
    refine ⟨j, SetLike.ext fun z => ?_⟩
    obtain ⟨z, rfl⟩ := e'.surjective z
    rw [Valuation.mem_valuationSubring_iff, key j p l, ← Valuation.mem_valuationSubring_iff, ← eq]; rfl

theorem jacobian_common_zero (Δ : ApproximateRootTranslations K L m) (hΔ : ∀ b, ∀ c ∈ Δ.exists_curve_derivation_bound b, c.FiberwisePrimePresentation ⊤) :
    ∃ s : Finset K, ∀ R : Subring K, ↑s ⊆ (R : Set K) → ∀ b, ∀ c ∈ Δ.exists_curve_derivation_bound b, c.FiberwisePrimePresentation R := by
  have : ∀ c : AnalyticLocalSection K L m, ∃ s : Finset K, c.FiberwisePrimePresentation ⊤ → ∀ R : Subring K, ↑s ⊆ (R : Set K) → c.FiberwisePrimePresentation R := by
    intro c
    by_cases hc : c.FiberwisePrimePresentation ⊤
    · obtain ⟨α, hα, β, hβ, e⟩ := hc
      obtain ⟨s, -, hs⟩ := (h.eventually_transfer_to_alg_closed_fields K L).1 _ α ⊤ hα
      obtain ⟨t, -, ht⟩ := (h.eventually_transfer_to_alg_closed_fields K L).1 _ β ⊤ hβ
      exact ⟨s ∪ t, fun _ R hR => ⟨α, hs R (.trans (by simp) hR), β, ht R (.trans (by simp) hR), e⟩⟩
    · exact ⟨∅, fun a => (hc a).elim⟩
  choose s hs using this
  refine ⟨Finset.univ.biUnion fun b => (Δ.exists_curve_derivation_bound b).biUnion s, fun R hR b c hc =>
    hs c (hΔ b c hc) R fun t ht => hR ?_⟩
  simpa only [Finset.mem_coe, Finset.mem_biUnion] using ⟨b, Finset.mem_univ _, c, hc, ht⟩

theorem exists_finite_exceptional_set (hg : 2 < 2 * g + m) (A : Subring K) [Algebra.IsAlgebraic A K] {G : A[X][Y]} (local_congruence_of_intertwining : G.Monic)
    {a b : Fin m → A} (hab : ∀ j, G.evalEval (a j) (b j) = 0) : ∃ (σ : A) (T : Set (Moc_100 m)), σ ≠ 0 ∧ T.Finite ∧
    ∀ ψ : A →+* k, Function.Surjective ψ → ψ σ ≠ 0 → AuxiliaryPolynomialBounds g N T (G.map (mapRingHom ψ)) (ψ ∘ a) (ψ ∘ b) := by
  by_cases z : ∀ ψ : A →+* k, Function.Surjective ψ → AuxiliaryPolynomialBounds g N ∅ (G.map (mapRingHom ψ)) (ψ ∘ a) (ψ ∘ b)
  · exact ⟨1, ∅, one_ne_zero, Set.finite_empty, fun ψ s _ => z ψ s⟩
  simp only [AuxiliaryPolynomialBounds, not_forall] at z
  obtain ⟨h_loc_16503, s₀, M₀, _, _, _, P₀, x₀, y₀, rfl, i₀, μ₀, -⟩ := z
  have := finite_dimensional_adjoin_transcendental μ₀.tr
  obtain ⟨L, _, _, _, x, y, tr, top, root⟩ := exists_common_field_of_definition (G.map (mapRingHom A.subtype))
    (by rw [local_congruence_of_intertwining.natDegree_map, ← local_congruence_of_intertwining.natDegree_map (mapRingHom h_loc_16503), μ₀.degree]; exact finrank_pos)
  obtain ⟨le, hd, -⟩ := reduce h s₀ local_congruence_of_intertwining tr top root μ₀
  choose Q hx hy using fun j => cone_condition_of_prime_windows (a := (a j : K)) (b := (b j : K)) top tr (local_congruence_of_intertwining.map _)
    (by rw [local_congruence_of_intertwining.natDegree_map, hd]) root
    ((map_mapRingHom_evalEval A.subtype G _ _).trans (by rw [hab j, map_zero]))
  have inj : Function.Injective Q := fun j j' e => i₀ <| (μ₀.point j' _).2 <| by
    have e1 : a j' = a j := Subtype.ext (constant_eq_of_valuation_sub_lt_one (Q j') (hx j') (e ▸ hx j))
    have e2 : b j' = b j := Subtype.ext (constant_eq_of_valuation_sub_lt_one (Q j') (hy j') (e ▸ hy j))
    simpa only [Function.comp, e1, e2] using (μ₀.point j _).1 rfl
  have := finite_dimensional_adjoin_transcendental tr
  obtain ⟨d, d1⟩ := weighted_submodule_valuation_condition tr
  have d0 : d ≠ 0 := fun e => by simp [e] at d1
  obtain ⟨Δ, good⟩ := h.number_field_valuation_spec_1 K L ⊤ (fun _ => trivial) m Q d inj (by omega) d0
  obtain ⟨s, hs⟩ := jacobian_common_zero h Δ (h.specialise_1 K L ⊤ (fun _ => trivial) m Q d 16 Δ _ d0 good).1
  obtain ⟨B, j, hj, rfl, sub⟩ := h.valuation_condition_of_derivation_atlas K L m Q d Δ s inj (by omega) d0 good
  have F := full_of_is_algebraic A
  obtain ⟨σ, h_arg_7422, h_loc_2974, H⟩ := (F.hypersurface_of_finite_trdeg B.ρ j).and <| (F.eventually_cover_subset h good.tr tr).and <|
    (eventually_all.2 fun i => F.exists_column_choice_for_det_product h good.tr (Q i) (hx i).le).and
      (eventually_all.2 fun i => F.exists_column_choice_for_det_product h good.tr (Q i) (hy i).le)
  refine ⟨⟨σ, h_arg_7422⟩, {⟨K, L, Q, d, d0, B, j, hj⟩}, fun e => h_loc_2974 (congrArg Subtype.val e), Set.finite_singleton _,
    fun ψ h_loc_3817 hlo_116 M _ _ _ P x' y' _ _ μ => ⟨_, rfl, ?_⟩⟩
  obtain ⟨-, -, W, V, e, e', le, hq, u, hV, he, r⟩ := reduce h h_loc_3817 local_congruence_of_intertwining tr top root μ
  obtain ⟨h1, h2, h3, h4⟩ := H W le hq (u _ hlo_116)
  have hf : exists_bounded_irreducible_cover W (B.Δ j).f = {V} :=
    (Set.Nonempty.subset_singleton_iff (h.closure K L W hq _ good.tr).2.1).1 (hV ▸ h2)
  obtain ⟨Φ⟩ := (h.specialise_1 K L W hq m Q d 16 _ _ d0 (B.good j hj)).2 h1 (hs _ sub) V hf
  refine eventually_siegel_family_estimate e e' he Φ (valuation_chart_of_transcendental h hq good.tr hf e e' he Q _ _ (fun i => ⟨h3 i, hx i⟩) (fun i => ⟨h4 i, hy i⟩)
    fun i P' p q => (μ.point i P').2 ?_)
  rw [(r _).1] at p
  rw [(r _).2] at q
  exact ⟨p, q⟩

end w_arith.UniformTestBounds.ValuationExtension_12
