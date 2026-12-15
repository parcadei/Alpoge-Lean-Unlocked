module
public import P.ExistsNormalizedGenericPoint_M89247

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.PolynomialExponents
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A E : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A] [Ring E] [Algebra K E]

def pro_100 {t : Mat_100 dep →₀ E} (ht : PeriodicSubmodule p K t) (f : A →ₐ[K] E) : Inv_100 K A (ι → ℕ) where
  G S := (local_sq_error_cutoff_estimate p K t S).comap f.toLinearMap
  mono h := Submodule.comap_mono (Submodule.span_mono fun _ ⟨I, hI, e⟩ => ⟨I, h _ hI, e⟩)
  one h := Submodule.subset_span ⟨0, by rwa [compatible_level_operator_bound], by simp [ht.zero]⟩
  mul h x y hx hy := by simpa using ht.mul_mem_of_add_weights h hx hy

theorem cutoff_preimage_membership {t : Mat_100 dep →₀ E} (ht : PeriodicSubmodule p K t) {f : A →ₐ[K] E} {S : (ι → ℕ) → Prop} {x : A} :
    x ∈ (pro_100 ht f).G S ↔ f x ∈ local_sq_error_cutoff_estimate p K t S := Iff.rfl

variable [CharP K p] {D : ℕ} {t : Mat_100 (relation_term_degree dep) →₀ E} {f : A →ₐ[K] E}

theorem periodic_relation_of_coefficients (hc : WittExponentialCoefficients p c) (ht : PeriodicSubmodule p K t)
    (h_loc_11894 : ∀ I (β : RelationTerm dep), p ^ (D + β.1.2 + 1) ≤ exists_ring_maps_with_nilpotent_images p I β → t I = 0) (hf : Function.Injective f)
    {T : Pol_101 A (relation_term_degree dep)} (hT : WittCharacter p T) (hcoeff : ∀ I, f (T.coeff I) = t I)
    (com_102 : ∀ y : WittCoordinateLift p (RelationTerm dep) K, f (ev A (relation_term_degree dep) (WittCoordinateLift.map (algebraMap K A) y) T) = val t y) :
    ∃ n M, FilteredNilpotentGenerators p (pro_100 ht f) D n ∧ (∀ β : RelationTerm dep, D + β.1.2 + 1 ≤ M) ∧ ∀ z : RelationTerm dep → ℤ, val t (integer_witt_lift p K z) =
      f (∏ β, ∏ i ∈ Finset.range M, witt_coordinate_eval_1 c (β.1.2 + 1) (z β : WittVector p A) (n β i)) := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun β : RelationTerm dep => D + β.1.2 + 1
  obtain ⟨n, h1, h2, h3⟩ := hT.exists_witt_coefficients_of_support_bound hc K M fun I β hI => hf (by
    rw [hcoeff, map_zero, h_loc_11894 I β ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos (hM β)).trans hI)])
  refine ⟨n, M, ⟨fun β i => ?_, h2, fun β x hx => hf ?_⟩, hM, fun z => ?_⟩
  · refine (Submodule.span_le.2 ?_ : weighted_polynomial_span p K T _ ≤ _) (h1 β i)
    rintro _ ⟨I, hI, rfl⟩
    exact (cutoff_preimage_membership ht).2 (Submodule.subset_span ⟨I, hI, hcoeff I⟩)
  · have hb : local_sq_error_cutoff_estimate p K t (fun w => p ^ (D + β.1.2 + 1) ≤ w β) ≤ ⊥ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact h_loc_11894 I β hI
    rw [map_zero]
    exact hb ((cutoff_preimage_membership ht).1 hx)
  · rw [← com_102, WittCoordinateLift.map_integer_witt_lift, h3, map_prod (ev A _ _)]
    refine congrArg f (Finset.prod_congr rfl fun β _ => ?_)
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => eval_witt_character (char_cast_eq_zero K) z β i _

omit [CharP K p] in
theorem map_mem_sup_submodules {ht : PeriodicSubmodule p K t} {S : Mat_100 dep → Prop} {x : A}
    (hx : x ∈ ((pro_100 ht f).exi_108 (shift p D)).G S) : f x ∈ ⨆ s ∈ {s | S s}, relation_coefficient_span p K D t s := by
  refine (Submodule.span_le.2 ?_ : local_sq_error_cutoff_estimate p K t _ ≤ _) ((cutoff_preimage_membership ht).1 hx)
  rintro _ ⟨I, ⟨s, hs, hI⟩, rfl⟩
  exact le_iSup₂_of_le (f := fun s (_ : s ∈ {s | S s}) => relation_coefficient_span p K D t s) s hs le_rfl
    (Submodule.subset_span ⟨I, congrFun hI, rfl⟩)

theorem filtered_nilpotent_change_bound (hc : WittExponentialCoefficients p c) {ht : PeriodicSubmodule p K t} {n : RelationTerm dep → ℕ → A} (h : FilteredNilpotentGenerators p (pro_100 ht f) D n) {M' : ℕ}
    {ν : ι → ℕ → A} (g : FilteredNilpotentSystem p c (pro_100 ht f) D n M' ν) {M : ℕ} (hM : ∀ β : RelationTerm dep, D + β.1.2 + 1 ≤ M)
    (com_102 : ∀ z : RelationTerm dep → ℤ, val t (integer_witt_lift p K z) =
      f (∏ β, ∏ i ∈ Finset.range M, witt_coordinate_eval_1 c (β.1.2 + 1) (z β : WittVector p A) (n β i))) :
    Lift p K D t (integer_weight_polynomial p dep c K) (f.comp (aeval fun β : RelationTerm dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)))
      fun β => f (n β D) where
  coordinate_mem_first_power β := by
    refine (cutoff_preimage_membership ht).1 ((pro_100 ht f).mono ?_ (h.mem_shifted_weight_space β 0))
    rintro _ ⟨_, rfl, rfl⟩ γ
    rfl
  lead a L hL hL' := by
    have e : (L.map fun β => f (n β D) ^ a β).prod = f (∏ β, n β D ^ a β) := by
      rw [← Finset.eq_univ_of_forall (s := L.toFinset) fun β => List.mem_toFinset.2 (hL' β),
        List.prod_toFinset _ hL, map_list_prod, List.map_map]
      simp [Function.comp_def]
    rw [e, AlgHom.comp_apply, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp), ← map_sub]
    exact map_mem_sup_submodules (g.lead h hc a)
  point z := by
    have hR : AdditiveRelation fun u w : RelationTerm dep → ℕ => ∀ β, w β ≤ u β :=
      ⟨fun _ => le_rfl, fun _ _ _ _ h h' β => add_le_add (h β) (h' β)⟩
    refine ⟨f (∏ β, place_interpolation_coeff p c D n β (z β.1.1)), (cutoff_preimage_membership ht).1 ?_, ?_⟩
    · have := (pro_100 ht f).prod_mem_both_filtrations hR Finset.univ (a := fun β => Pi.single β (2 * p ^ (D + β.1.2)))
        (x := fun β => place_interpolation_coeff p c D n β (z β.1.1)) fun β _ => (pro_100 ht f).mono (fun w hw γ => by
          by_cases e : γ = β
          · simpa [e] using hw.1
          · simp [hw.2 γ e]) (h.interpolation_coeff_mem_filtration hc β _)
      rwa [Finset.univ_sum_single fun β : RelationTerm dep => 2 * p ^ (D + β.1.2)] at this
    · have e : aeval (fun β : RelationTerm dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)) (integer_weight_polynomial p dep c K z) =
          ∏ β : RelationTerm dep, witt_coordinate_eval_1 c (dep β.1.1) (z β.1.1 : WittVector p A) (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) := by
        rw [integer_weight_polynomial, map_prod]
        refine Finset.prod_congr rfl fun β _ => ?_
        rw [← RingHom.coe_coe, map_witt_coordinate_eval_1, integer_witt_lift, map_intCast, RingHom.coe_coe, aeval_X]
      rw [com_102, ← map_mul, ← Finset.prod_mul_distrib, AlgHom.comp_apply, e, ← map_sub,
        Finset.prod_congr rfl fun β _ => h.interpolation_coeff_mul_prod hc β (z β.1.1) (hM β)]
      exact (cutoff_preimage_membership ht).1 (g.exi_109 h hc z)
  top β := by
    obtain ⟨q, hq, hq'⟩ := h.witt_coordinate_prime_pow_eval hc β
    refine ⟨f (place_interpolation_coeff p c D n β ((p : ℤ) ^ β.1.2)), (cutoff_preimage_membership ht).1 (h.interpolation_coeff_mem_filtration hc β _), q, hq, ?_⟩
    rw [com_102, Finset.prod_eq_single β, ← map_mul, Pi.single_eq_same, h.interpolation_coeff_mul_prod hc β _ (hM β), hq',
      ← map_pow, Polynomial.aeval_algHom_apply]
    · intro γ _ hγ
      rw [Pi.single_eq_of_ne hγ, Int.cast_zero]
      exact Finset.prod_eq_one fun i _ => witt_coordinate_eval_zero_1 hc.zero _ _
    · exact fun hβ => absurd (Finset.mem_univ β) hβ

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialExponents
