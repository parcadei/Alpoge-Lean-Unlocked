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
    (com_102 : ∀ y : WittCoordinateLift p (RelationTerm dep) K,
      f (ev A (relation_term_degree dep) (WittCoordinateLift.map (algebraMap K A) y) T) = val t y) :
    ∃ n M, FilteredNilpotentGenerators p (pro_100 ht f) D n ∧ (∀ β : RelationTerm dep, D + β.1.2 + 1 ≤ M) ∧
      ∀ z : RelationTerm dep → ℤ, val t (integer_witt_lift p K z) =
        f (∏ β, ∏ i ∈ Finset.range M, witt_coordinate_eval_1 c (β.1.2 + 1) (z β : WittVector p A) (n β i)) := by
  have hp := char_cast_eq_zero (p := p) K (A := A)
  obtain ⟨M, hM, adj_101⟩ := exists_lipschitz_remainder (p := p) T
  obtain ⟨n, hn, hnil, e⟩ := WittCharacter.exists_witt_coefficients_of_support_bound hc K hT (D + M) fun I β h =>
    adj_101 I β ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_add_left _ _)).trans h)
  refine ⟨n, _, ⟨fun β i => ?_, hnil, fun β x hx => hf ?_⟩, fun β => Nat.add_le_add_left (hM β) D,
    fun z => ?_⟩
  · refine (Submodule.span_le.2 ?_ : _ ≤ (pro_100 ht f).G (· = Pi.single β (p ^ i))) (hn β i)
    rintro _ ⟨I, hI, rfl⟩
    exact Submodule.subset_span ⟨I, hI, hcoeff I⟩
  · rw [map_zero, ← Submodule.mem_bot K]
    refine (Submodule.span_le.2 ?_ : local_sq_error_cutoff_estimate p K t _ ≤ ⊥) ((cutoff_preimage_membership ht).1 hx)
    rintro _ ⟨I, hI, rfl⟩
    exact h_loc_11894 I β hI
  · rw [← com_102, show WittCoordinateLift.map (algebraMap K A) (integer_witt_lift p K z) = integer_witt_lift p A z from
      funext fun l => map_intCast (WittVector.map _) _, e]
    simp only [map_prod, eval_witt_character hp]
    rfl
omit [CharP K p] in
theorem map_mem_sup_submodules {ht : PeriodicSubmodule p K t} {S : Mat_100 dep → Prop} {x : A}
    (hx : x ∈ ((pro_100 ht f).exi_108 (shift p D)).G S) : f x ∈ ⨆ s ∈ {s | S s}, relation_coefficient_span p K D t s := by
  refine (Submodule.span_le.2 ?_ : local_sq_error_cutoff_estimate p K t _ ≤ _) ((cutoff_preimage_membership ht).1 hx)
  rintro _ ⟨I, ⟨s, hs, e⟩, rfl⟩
  exact (le_iSup₂ (f := fun s _ => relation_coefficient_span p K D t s) s hs)
    (Submodule.subset_span ⟨I, congrFun e, rfl⟩)
theorem filtered_nilpotent_change_bound (hc : WittExponentialCoefficients p c) {ht : PeriodicSubmodule p K t} {n : RelationTerm dep → ℕ → A}
    (h : FilteredNilpotentGenerators p (pro_100 ht f) D n) {M' : ℕ} {ν : ι → ℕ → A} (g : FilteredNilpotentSystem p c (pro_100 ht f) D n M' ν) {M : ℕ}
    (hM : ∀ β : RelationTerm dep, D + β.1.2 + 1 ≤ M)
    (com_102 : ∀ z : RelationTerm dep → ℤ, val t (integer_witt_lift p K z) =
      f (∏ β, ∏ i ∈ Finset.range M, witt_coordinate_eval_1 c (β.1.2 + 1) (z β : WittVector p A) (n β i))) :
    Lift p K D t (integer_weight_polynomial p dep c K) (f.comp (aeval fun β : RelationTerm dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)))
      fun β => f (n β D) := by
  refine ⟨fun β => ?_, fun a L hL hL' => ?_, fun z => ?_, fun β => ?_⟩
  · refine (cutoff_preimage_membership ht).1 ((pro_100 ht f).mono (fun w ⟨s, hs, e⟩ β' => by subst hs e; simp [shift])
      (h.mem_shifted_weight_space β 0))
  · have e1 : (L.map fun β => f (n β D) ^ a β).prod = f (∏ β, n β D ^ a β) := by
      simp only [← Finset.eq_univ_of_forall fun β => List.mem_toFinset.2 (hL' β),
        List.prod_toFinset _ hL, map_list_prod, List.map_map, Function.comp_def, map_pow]
    rw [e1, AlgHom.comp_apply, aeval_monomial, map_one, one_mul,
      Finsupp.prod_fintype _ _ fun _ => pow_zero _, ← map_sub]
    exact map_mem_sup_submodules (g.lead h hc a)
  · refine ⟨f (∏ β, place_interpolation_coeff p c D n β (z β.1.1)), (cutoff_preimage_membership ht).1 ((pro_100 ht f).mono (fun w hw β => by
        simpa [Finset.sum_apply, Pi.single_apply] using hw β)
      ((pro_100 ht f).prod_mem_both_filtrations (R := fun a w : RelationTerm dep → ℕ => w ≤ a) ⟨le_rfl, fun _ _ _ _ => add_le_add⟩
        Finset.univ (a := fun β => Pi.single β (2 * p ^ (D + β.1.2))) fun β _ =>
          (pro_100 ht f).mono (fun w hw => Pi.le_def.2 fun β' => by
            rcases eq_or_ne β' β with rfl | hb <;> simp [hw.1, hw.2 _, *])
            (h.interpolation_coeff_mem_filtration hc β (z β.1.1)))), ?_⟩
    rw [AlgHom.comp_apply, integer_weight_polynomial, map_prod, com_102, ← map_mul, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun β _ => h.interpolation_coeff_mul_prod hc β (z β.1.1) (hM β), ← map_sub]
    convert (cutoff_preimage_membership ht).1 (g.exi_109 h hc z) using 5
    exact (map_witt_coordinate_eval_1 c _ (aeval (R := K) fun β : RelationTerm dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)).toRingHom
      _ _).trans (by simp [integer_witt_lift])
  · obtain ⟨q, tan_101, hq⟩ := h.witt_coordinate_prime_pow_eval hc β
    refine ⟨f (place_interpolation_coeff p c D n β ((p : ℤ) ^ β.1.2)), (cutoff_preimage_membership ht).1 (h.interpolation_coeff_mem_filtration hc β _), q, tan_101, ?_⟩
    rw [com_102, ← map_mul, Finset.prod_eq_single β, Pi.single_eq_same, h.interpolation_coeff_mul_prod hc β _ (hM β),
      hq, ← Polynomial.aeval_algHom_apply, map_pow]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, Int.cast_zero]
      refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun k _ => ?_
      rw [WittVector.zero_coeff, zero_mul, Finset.sum_eq_single 0, pow_zero, mul_one, hc.zero,
        Nat.cast_one]
      · exact fun j _ hj => by rw [zero_pow hj, mul_zero]
      · simp [pow_pos (Fact.out : p.Prime).pos]
    · exact fun h => absurd (Finset.mem_univ β) h
end Ari_102.Pri_101.PolynomialElimination_2.PolynomialExponents
