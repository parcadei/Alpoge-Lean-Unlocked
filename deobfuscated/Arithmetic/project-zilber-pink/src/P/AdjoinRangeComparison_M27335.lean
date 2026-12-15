import Mathlib
import P.CompareCompatibleMatrixImages_M70059
import P.ExistsUniformValuationBoundOfIsAlgebra_M68187
import P.DifferentialMemClosureOfUniformizer_M04783

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace differentiable_map_condition_3.finite_place_chordal_distance_properties

open AnalyticFieldExtensions_1.S.IntermediateFieldPolynomial AlgebraicIndependent

noncomputable section

theorem generated_field_ne_top {C F ι : Type} [Field C] [Field F] [Algebra C F] [Finite ι] (x : ι → F) :
    AnalyticFieldExtensions_1.exi_111 C (Set.range x) ≠ ⊤ :=
  ne_top_of_le_ne_top (Set.finite_range x).encard_lt_top.ne
    ((AlgebraicIndependent.matroid C F).eRk_le_encard _)

theorem adjoin_range_comparison {C F ι : Type} [Field C] [Field F] [Algebra C F] [Finite ι] (x : ι → F) :
    ((differentiable_map_condition_3.total_degree_aeval_le_sq C x : ℕ) : ℕ∞) = AnalyticFieldExtensions_1.exi_111 C (Set.range x) :=
  ENat.coe_toNat (generated_field_ne_top x)

theorem total_degree_aeval_bound {C E E' ι : Type} [Field C] [Field E] [Field E'] [Algebra C E] [Algebra C E']
    [Finite ι] (x : ι → E) (y : ι → E')
    (h : ∀ G : MvPolynomial ι C, MvPolynomial.aeval x G = 0 → MvPolynomial.aeval y G = 0) :
    differentiable_map_condition_3.total_degree_aeval_le_sq C y ≤ differentiable_map_condition_3.total_degree_aeval_le_sq C x := by
  have key : AnalyticFieldExtensions_1.exi_111 C (Set.range y) ≤ AnalyticFieldExtensions_1.exi_111 C (Set.range x) := by
    show (AlgebraicIndependent.matroid C E').eRk (Set.range y) ≤
      (AlgebraicIndependent.matroid C E).eRk (Set.range x)
    rw [← Set.image_univ, ← Set.image_univ, ← Matroid.eRk_comap, ← Matroid.eRk_comap]
    obtain ⟨I, hI⟩ := ((AlgebraicIndependent.matroid C E').comap y).exists_isBasis' Set.univ
    rw [← hI.encard_eq_eRk]
    have hy := (comap_indep_iff_algebraic_independent (C := C) y I).1 hI.indep
    rw [algebraic_independent_iff_rename_injective] at hy
    have hind : ((AlgebraicIndependent.matroid C E).comap x).Indep I := by
      rw [comap_indep_iff_algebraic_independent, algebraic_independent_iff_rename_injective]
      exact fun p hp => hy p (h _ hp)
    exact hind.encard_le_eRk_of_subset (Set.subset_univ I)
  have h2 : ((differentiable_map_condition_3.total_degree_aeval_le_sq C y : ℕ) : ℕ∞) ≤ ((differentiable_map_condition_3.total_degree_aeval_le_sq C x : ℕ) : ℕ∞) := by
    rw [adjoin_range_comparison, adjoin_range_comparison]; exact key
  exact_mod_cast h2

theorem exists_transcendence_subfamily : ∀ (C E ι : Type) [Field C] [Field E] [Algebra C E] [Fintype ι] (x : ι → E),
    ∃ I : Finset ι, I.card = differentiable_map_condition_3.total_degree_aeval_le_sq C x ∧ AlgebraicIndependent C (fun i : I => x i) ∧
      ∀ i, IsAlgebraic (IntermediateField.adjoin C (Set.range fun i : I => x i)) (x i) := by
  intro C E ι _ _ _ _ x
  classical
  obtain ⟨I, hI⟩ := ((AlgebraicIndependent.matroid C E).comap x).exists_isBasis' Set.univ
  have hfin : I.Finite := Set.toFinite I
  rw [← hfin.coe_toFinset] at hI
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · have h1 := hI.encard_eq_eRk
    rw [Matroid.eRk_comap, Set.image_univ, Set.encard_coe_eq_coe_finsetCard] at h1
    have h2 : ((hfin.toFinset.card : ℕ) : ℕ∞) = ((differentiable_map_condition_3.total_degree_aeval_le_sq C x : ℕ) : ℕ∞) := by
      rw [adjoin_range_comparison]; exact h1
    exact_mod_cast h2
  · exact (comap_indep_iff_algebraic_independent (C := C) x _).1 hI.indep
  · intro i
    have hi : i ∈ ((AlgebraicIndependent.matroid C E).comap x).closure (hfin.toFinset : Set ι) := by
      rw [hI.closure_eq_closure]
      exact ((AlgebraicIndependent.matroid C E).comap x).subset_closure Set.univ (by simp)
        (Set.mem_univ i)
    rw [Matroid.comap_closure_eq, Set.mem_preimage, AnalyticFieldExtensions_1.S.IntermediateFieldPolynomial.differential_mem_closure_of_uniformizer] at hi
    have hr : (Set.range fun i : hfin.toFinset => x i) = x '' (hfin.toFinset : Set ι) := by
      ext z; simp
    rw [hr]; exact hi

theorem power_span_element_mem_adjoin {K E ι κ : Type} [Field K] [Field E] [Algebra K E] [Fintype ι]
    (y : ι → E) (b : κ → ι → ℤ) (l : κ) :
    differentiable_map_condition_3.exists_uniform_valuation_bound_of_is_algebraic b y l ∈ IntermediateField.adjoin K (Set.range y) := by
  unfold differentiable_map_condition_3.exists_uniform_valuation_bound_of_is_algebraic differentiable_map_condition_3.exi_136
  exact prod_mem fun i _ => zpow_mem (IntermediateField.subset_adjoin K (Set.range y) (Set.mem_range_self i)) _

theorem power_span_mem_generated_field : ∀ (C E ι κ π : Type) [Field C] [Field E] [CharZero C] [CharZero E] [Algebra C E]
    [Fintype ι] [Fintype κ] [Fintype π] (p : π → E) (y : ι → E) (b : κ → ι → ℤ),
    (∀ l, differentiable_map_condition_3.exists_uniform_valuation_bound_of_is_algebraic b y l ∈ IntermediateField.adjoin C (Set.range p)) →
      differentiable_map_condition_3.total_degree_aeval_le_sq C (Sum.elim p y) + differentiable_map_condition_3.total_degree_aeval_le_sq ℚ (differentiable_map_condition_3.exists_uniform_valuation_bound_of_is_algebraic b y) ≤ differentiable_map_condition_3.total_degree_aeval_le_sq C p + differentiable_map_condition_3.total_degree_aeval_le_sq ℚ y := by
  intro C E ι κ π _ _ _ _ _ _ _ _ p y b hb
  obtain ⟨K1, hK1⟩ : ∃ K : IntermediateField ℚ E,
      K = IntermediateField.adjoin ℚ (Set.range (differentiable_map_condition_3.exists_uniform_valuation_bound_of_is_algebraic b y)) := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K : IntermediateField C E, K = IntermediateField.adjoin C (Set.range p) :=
    ⟨_, rfl⟩
  have hsub : ∀ a : E, a ∈ K1 → a ∈ K2 := by
    intro a ha
    rw [hK1] at ha
    rw [hK2]
    have hle : (IntermediateField.adjoin ℚ (Set.range (differentiable_map_condition_3.exists_uniform_valuation_bound_of_is_algebraic b y)) : Set E) ⊆
        (IntermediateField.adjoin C (Set.range p) : Set E) := by
      rw [IntermediateField.adjoin_subset_adjoin_iff]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨q, rfl⟩
        rw [eq_ratCast]
        exact SubfieldClass.ratCast_mem (IntermediateField.adjoin C (Set.range p)) q
      · rintro _ ⟨l, rfl⟩
        exact hb l
    exact hle ha
  let _i1 : Algebra K1 K2 := RingHom.toAlgebra
    { toFun := fun a => ⟨a.1, hsub a.1 a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have _i2 : IsScalarTower K1 K2 E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hc1 := intermediate_field_bound_holds_1 C E (Set.range y) (Set.range p)
  rw [← hK2] at hc1
  have nor_101 := intermediate_field_bound_holds_1 ℚ E (Set.range y) (Set.range (differentiable_map_condition_3.exists_uniform_valuation_bound_of_is_algebraic b y))
  rw [← hK1] at nor_101
  have hb2 := intermediate_field_integer_property_2 ℚ E (Set.range (differentiable_map_condition_3.exists_uniform_valuation_bound_of_is_algebraic b y)) (Set.range y) (by
    rintro _ ⟨l, rfl⟩
    have hm := power_span_element_mem_adjoin (K := ℚ) y b l
    exact (isAlgebraic_algebraMap (⟨_, hm⟩ : IntermediateField.adjoin ℚ (Set.range y))))
  have hd := analytic_field_algebra_theorem K1 K2 E (Set.range y)
  have hfin : ((differentiable_map_condition_3.total_degree_aeval_le_sq C (Sum.elim p y) : ℕ) : ℕ∞) + ((differentiable_map_condition_3.total_degree_aeval_le_sq ℚ (differentiable_map_condition_3.exists_uniform_valuation_bound_of_is_algebraic b y) : ℕ) : ℕ∞) ≤
      ((differentiable_map_condition_3.total_degree_aeval_le_sq C p : ℕ) : ℕ∞) + ((differentiable_map_condition_3.total_degree_aeval_le_sq ℚ y : ℕ) : ℕ∞) := by
    rw [adjoin_range_comparison, adjoin_range_comparison, adjoin_range_comparison, adjoin_range_comparison, Set.Sum.elim_range, Set.union_comm, hc1, ← hb2,
      Set.union_comm, nor_101]
    calc AnalyticFieldExtensions_1.exi_111 C (Set.range p) + AnalyticFieldExtensions_1.exi_111 K2 (Set.range y) + AnalyticFieldExtensions_1.exi_111 ℚ (Set.range (differentiable_map_condition_3.exists_uniform_valuation_bound_of_is_algebraic b y))
        ≤ AnalyticFieldExtensions_1.exi_111 C (Set.range p) + AnalyticFieldExtensions_1.exi_111 K1 (Set.range y) + AnalyticFieldExtensions_1.exi_111 ℚ (Set.range (differentiable_map_condition_3.exists_uniform_valuation_bound_of_is_algebraic b y)) := by
          gcongr
      _ = AnalyticFieldExtensions_1.exi_111 C (Set.range p) + (AnalyticFieldExtensions_1.exi_111 ℚ (Set.range (differentiable_map_condition_3.exists_uniform_valuation_bound_of_is_algebraic b y)) + AnalyticFieldExtensions_1.exi_111 K1 (Set.range y)) := by
          ring
  exact_mod_cast hfin

theorem exists_bounded_integer_lift {ι : Type} (G : MvPolynomial ι ℚ) : ∃ N : ℕ, 0 < N ∧
    ∃ G' : MvPolynomial ι ℤ, MvPolynomial.map (Int.castRingHom ℚ) G' = MvPolynomial.C (N : ℚ) * G := by
  classical
  refine ⟨∏ c ∈ G.support, (G.coeff c).den, Finset.prod_pos (fun c _ => (G.coeff c).den_pos), ?_⟩
  have hmem : MvPolynomial.C ((∏ c ∈ G.support, (G.coeff c).den : ℕ) : ℚ) * G ∈
      Set.range (MvPolynomial.map (Int.castRingHom ℚ) : MvPolynomial ι ℤ → MvPolynomial ι ℚ) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro q hq
    obtain ⟨c, hc, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hq
    rw [MvPolynomial.coeff_C_mul]
    by_cases h0 : G.coeff c = 0
    · exact ⟨0, by simp [h0]⟩
    · have hcs : c ∈ G.support := MvPolynomial.mem_support_iff.mpr h0
      obtain ⟨M, hM⟩ := Finset.dvd_prod_of_mem (fun c => (G.coeff c).den) hcs
      refine ⟨(M : ℤ) * (G.coeff c).num, ?_⟩
      rw [hM, eq_intCast]
      push_cast
      rw [← Rat.mul_den_eq_num (G.coeff c)]
      ring
  obtain ⟨G', hG'⟩ := hmem
  exact ⟨G', hG'⟩

theorem rational_eval_zero_iff_of_integer_relations {E E' ι : Type} [Field E] [Field E'] [CharZero E] [CharZero E']
    (x : ι → E) (y : ι → E')
    (h : ∀ G : MvPolynomial ι ℤ, MvPolynomial.aeval x G = 0 ↔ MvPolynomial.aeval y G = 0)
    (G : MvPolynomial ι ℚ) : MvPolynomial.aeval x G = 0 ↔ MvPolynomial.aeval y G = 0 := by
  obtain ⟨N, hN, G', hG'⟩ := exists_bounded_integer_lift G
  have ex : ∀ {F : Type} [Field F] [CharZero F] (z : ι → F),
      MvPolynomial.aeval z G = 0 ↔ MvPolynomial.aeval z G' = 0 := by
    intro F _ _ z
    have e1 : MvPolynomial.aeval z (MvPolynomial.map (Int.castRingHom ℚ) G') =
        MvPolynomial.aeval z G' := by
      rw [show (Int.castRingHom ℚ) = algebraMap ℤ ℚ from rfl, MvPolynomial.aeval_map_algebraMap]
    rw [hG', map_mul, MvPolynomial.aeval_C] at e1
    rw [← e1]
    have hN' : (algebraMap ℚ F (N : ℚ)) ≠ 0 := by
      rw [map_natCast]; exact_mod_cast hN.ne'
    constructor
    · intro h0; rw [h0, mul_zero]
    · intro h0; exact (mul_eq_zero.mp h0).resolve_left hN'
  rw [ex x, ex y]
  exact h G'

theorem transfer_integer_polynomial_relations : ∀ (E E' ι κ : Type) [Field E] [Field E'] [CharZero E] [CharZero E'] [Fintype ι]
    [Fintype κ] (x : ι → E) (y : ι → E') (b : κ → ι → ℤ),
    (∀ G : MvPolynomial ι ℤ, MvPolynomial.aeval x G = 0 ↔ MvPolynomial.aeval y G = 0) →
      differentiable_map_condition_3.total_degree_aeval_le_sq ℚ (differentiable_map_condition_3.exists_uniform_valuation_bound_of_is_algebraic b x) = differentiable_map_condition_3.total_degree_aeval_le_sq ℚ (differentiable_map_condition_3.exists_uniform_valuation_bound_of_is_algebraic b y) ∧ differentiable_map_condition_3.total_degree_aeval_le_sq ℚ x = differentiable_map_condition_3.total_degree_aeval_le_sq ℚ y := by
  intro E E' ι κ _ _ _ _ _ _ x y b h
  have hQ := rational_eval_zero_iff_of_integer_relations x y h
  let affine_relation_system_and : MvPolynomial ι ℚ →ₐ[ℚ] E := MvPolynomial.aeval x
  let I : Ideal (MvPolynomial ι ℚ) := RingHom.ker affine_relation_system_and
  haveI : I.IsPrime := RingHom.ker_isPrime affine_relation_system_and
  let fx : (MvPolynomial ι ℚ ⧸ I) →ₐ[ℚ] E := Ideal.kerLiftAlg affine_relation_system_and
  have hfx : Function.Injective fx := Ideal.kerLiftAlg_injective affine_relation_system_and
  let exists_map_of_commuting_action : (MvPolynomial ι ℚ ⧸ I) →ₐ[ℚ] E' := Ideal.Quotient.liftₐ I (MvPolynomial.aeval y)
    (fun a ha => (hQ a).1 (RingHom.mem_ker.mp ha))
  have h_loc_12226 : ∀ q : MvPolynomial ι ℚ, exists_map_of_commuting_action (Ideal.Quotient.mk I q) = MvPolynomial.aeval y q :=
    fun q => rfl
  have h_loc_7114 : ∀ q : MvPolynomial ι ℚ, fx (Ideal.Quotient.mk I q) = MvPolynomial.aeval x q :=
    fun q => rfl
  have hfy : Function.Injective exists_map_of_commuting_action := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [h_loc_12226] at hr
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (RingHom.mem_ker.mpr ((hQ q).2 hr))
  let K := FractionRing (MvPolynomial ι ℚ ⧸ I)
  let h_loc_2821 : K →ₐ[ℚ] E := IsFractionRing.liftAlgHom hfx
  let h_loc_10192 : K →ₐ[ℚ] E' := IsFractionRing.liftAlgHom hfy
  let t : ι → K := fun i => algebraMap (MvPolynomial ι ℚ ⧸ I) K (Ideal.Quotient.mk I (MvPolynomial.X i))
  have htx : ∀ i, h_loc_2821 (t i) = x i := by
    intro i
    simp only [h_loc_2821, t, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
    exact (h_loc_7114 (MvPolynomial.X i)).trans (MvPolynomial.aeval_X x i)
  have h_loc_18247 : ∀ i, h_loc_10192 (t i) = y i := by
    intro i
    simp only [h_loc_10192, t, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
    exact (h_loc_12226 (MvPolynomial.X i)).trans (MvPolynomial.aeval_X y i)
  have transfer : ∀ {ν : Type} (u : ν → K),
      AnalyticFieldExtensions_1.exi_111 ℚ (Set.range fun l => h_loc_2821 (u l)) = AnalyticFieldExtensions_1.exi_111 ℚ (Set.range fun l => h_loc_10192 (u l)) := by
    intro ν u
    have hr := AnalyticFieldExtensions_1.S.IntermediateFieldPolynomial.intermediate_field_polynomial_condition_holds_8 ℚ E E' ν (fun l => h_loc_2821 (u l)) (fun l => h_loc_10192 (u l)) (fun G => by
      rw [← MvPolynomial.comp_aeval_apply, ← MvPolynomial.comp_aeval_apply,
        map_eq_zero_iff h_loc_2821 h_loc_2821.toRingHom.injective, map_eq_zero_iff h_loc_10192 h_loc_10192.toRingHom.injective])
      Set.univ
    simpa only [Set.image_univ] using hr
  have hpx : differentiable_map_condition_3.exists_uniform_valuation_bound_of_is_algebraic b x = fun l => h_loc_2821 (differentiable_map_condition_3.exists_uniform_valuation_bound_of_is_algebraic b t l) := by
    funext l; simp only [differentiable_map_condition_3.exists_uniform_valuation_bound_of_is_algebraic, differentiable_map_condition_3.exi_136, map_prod, map_zpow₀, htx]
  have hpy : differentiable_map_condition_3.exists_uniform_valuation_bound_of_is_algebraic b y = fun l => h_loc_10192 (differentiable_map_condition_3.exists_uniform_valuation_bound_of_is_algebraic b t l) := by
    funext l; simp only [differentiable_map_condition_3.exists_uniform_valuation_bound_of_is_algebraic, differentiable_map_condition_3.exi_136, map_prod, map_zpow₀, h_loc_18247]
  have hx' : x = fun i => h_loc_2821 (t i) := funext fun i => (htx i).symm
  have hy' : y = fun i => h_loc_10192 (t i) := funext fun i => (h_loc_18247 i).symm
  constructor
  · unfold differentiable_map_condition_3.total_degree_aeval_le_sq; rw [hpx, hpy, transfer]
  · unfold differentiable_map_condition_3.total_degree_aeval_le_sq; rw [hx', hy', transfer]

theorem coordinate_norm_bound : differentiable_map_condition_3.coordinate_norm_bound_1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C E E' ι _ _ _ _ _ _ x y h
    exact total_degree_aeval_bound x y h
  · intro E E' ι κ _ _ _ _ _ _ x y b _ _ h
    exact transfer_integer_polynomial_relations E E' ι κ x y b h
  · exact power_span_mem_generated_field
  · exact exists_transcendence_subfamily

end

end differentiable_map_condition_3.finite_place_chordal_distance_properties
