import P.ExistsComplexLatticeRealization_M71681

noncomputable section

namespace w_arith.AbelianHeights_1.WeierstrassModelHeights

open Function

theorem is_integral_of_monic_integral_coeffs {R Ω : Type*} [CommRing R] [Field Ω] [Algebra R Ω] {x : Ω}
    (q : Polynomial Ω) (hq : q.Monic) (hx : q.eval x = 0)
    (hc : ∀ n, IsIntegral R (q.coeff n)) : IsIntegral R x := by
  have hl : q ∈ Polynomial.lifts (algebraMap (integralClosure R Ω) Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨r, hr, -, hrm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hq
  have h : IsIntegral (integralClosure R Ω) x :=
    ⟨r, hrm, by rw [← Polynomial.eval_map, hr]; exact hx⟩
  exact isIntegral_trans x h

theorem integral_of_mem_adjoin {k : Type} [Field k] {u x : field_extension_type k}
    (hx : x ∈ Algebra.adjoin k {u}) : IsIntegral (Algebra.adjoin k {u}) x :=
  isIntegral_algebraMap (R := Algebra.adjoin k {u}) (x := ⟨x, hx⟩)

theorem exists_pow_mul_mem_adjoin {k : Type} [Field k] {u : field_extension_type k} (hu : u ≠ 0) {b : field_extension_type k}
    (hb : b ∈ Algebra.adjoin k {u⁻¹}) : ∃ j : ℕ, u ^ j * b ∈ Algebra.adjoin k {u} := by
  have hu' : u ∈ Algebra.adjoin k {u} := Algebra.self_mem_adjoin_singleton k u
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨1, by rw [pow_one, mul_inv_cancel₀ hu]; exact one_mem _⟩
  | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    refine ⟨i + j, ?_⟩
    have e : u ^ (i + j) * (x + y) = u ^ j * (u ^ i * x) + u ^ i * (u ^ j * y) := by ring
    rw [e]
    exact add_mem (mul_mem (pow_mem hu' _) hi) (mul_mem (pow_mem hu' _) hj)
  | mul x y _ _ hx hy =>
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    refine ⟨i + j, ?_⟩
    have e : u ^ (i + j) * (x * y) = (u ^ i * x) * (u ^ j * y) := by ring
    rw [e]
    exact mul_mem hi hj

theorem pow_mul_mem_adjoin_mono {k : Type} [Field k] {u b : field_extension_type k} {i j : ℕ} (hij : i ≤ j)
    (h : u ^ i * b ∈ Algebra.adjoin k {u}) : u ^ j * b ∈ Algebra.adjoin k {u} := by
  have e : u ^ j * b = u ^ (j - i) * (u ^ i * b) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hij]
  rw [e]
  exact mul_mem (pow_mem (Algebra.self_mem_adjoin_singleton k u) _) h

theorem exists_pow_mul_mem_finite_place_subring {k : Type} [Field k] {u : field_extension_type k} (hu : u ≠ 0) {z : field_extension_type k}
    (hz : z ∈ finite_place_subring u⁻¹) : ∃ j : ℕ, u ^ j * z ∈ finite_place_subring u := by
  obtain ⟨P, h_loc_542, hPz⟩ := hz
  set Q := P.map (algebraMap (Algebra.adjoin k {u⁻¹}) (field_extension_type k)) with hQ
  have h_monic_31 : Q.Monic := h_loc_542.map _
  have hQz : Q.eval z = 0 := by rw [hQ, Polynomial.eval_map]; exact hPz
  have hc : ∀ n, ∃ j : ℕ, u ^ j * Q.coeff n ∈ Algebra.adjoin k {u} := by
    intro n
    rw [hQ, Polynomial.coeff_map]
    exact exists_pow_mul_mem_adjoin hu (P.coeff n).2
  choose automorphy_factor_pow_ne_zero_and_continuous differentiable_matrix_germ using hc
  refine ⟨(Finset.range (Q.natDegree + 1)).sup automorphy_factor_pow_ne_zero_and_continuous, ?_⟩
  set J := (Finset.range (Q.natDegree + 1)).sup automorphy_factor_pow_ne_zero_and_continuous
  have hu' : u ∈ Algebra.adjoin k {u} := Algebra.self_mem_adjoin_singleton k u
  refine is_integral_of_monic_integral_coeffs (Q.scaleRoots (u ^ J)) ((Polynomial.monic_scaleRoots_iff _).2 h_monic_31)
    (by rw [Polynomial.scaleRoots_eval_mul, hQz, mul_zero]) ?_
  intro n
  rw [Polynomial.coeff_scaleRoots]
  by_cases hn : n < Q.natDegree
  · have hle : automorphy_factor_pow_ne_zero_and_continuous n ≤ J := Finset.le_sup (Finset.mem_range.2 (by omega))
    have h1 := pow_mul_mem_adjoin_mono hle (differentiable_matrix_germ n)
    obtain ⟨m, hm⟩ : ∃ m, Q.natDegree - n = m + 1 := ⟨Q.natDegree - n - 1, by omega⟩
    have e : Q.coeff n * (u ^ J) ^ (Q.natDegree - n) = (u ^ J * Q.coeff n) * (u ^ J) ^ m := by
      rw [hm, pow_succ]; ring
    rw [e]
    exact (integral_of_mem_adjoin h1).mul (integral_of_mem_adjoin (pow_mem (pow_mem hu' _) _))
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero, mul_one]
    rcases Nat.eq_or_lt_of_le (not_lt.1 hn) with h | h
    · rw [← h, h_monic_31.coeff_natDegree]; exact isIntegral_one
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]; exact isIntegral_zero

theorem exists_frobenius_pow_mem_inf {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic F Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] (E : IntermediateField F Ω)
    (c : Ω) (hc : ∀ σ : Ω ≃ₐ[E] Ω, σ c = c) :
    ∃ i : ℕ, c ^ p ^ i ∈ E ⊓ separableClosure F Ω := by
  classical
  have h_loc_25211 : Algebra.IsAlgebraic E Ω :=
    Algebra.IsAlgebraic.extendScalars (R := F) (algebraMap F E).injective
  have : IsAlgClosure E Ω := ⟨inferInstance, h_loc_25211⟩
  have h_loc_15537 : IsAlgebraic E c := Algebra.IsAlgebraic.isAlgebraic c
  have hsep : (minpoly E c).natSepDegree = 1 := by
    rw [Polynomial.natSepDegree_eq_of_isAlgClosed Ω, Finset.card_eq_one]
    refine ⟨c, ?_⟩
    ext x
    rw [Multiset.mem_toFinset, Finset.mem_singleton, Polynomial.mem_aroots]
    constructor
    · rintro ⟨-, hx⟩
      obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' h_loc_15537 hx
      rw [← hσ]
      exact hc σ
    · intro hx
      rw [hx]
      exact ⟨minpoly.ne_zero h_loc_15537.isIntegral, minpoly.aeval E c⟩
  have hpc : c ∈ perfectClosure E Ω := mem_perfectClosure_iff_natSepDegree_eq_one.2 hsep
  have : CharP E p := (algebraMap E Ω).charP (algebraMap E Ω).injective p
  have : ExpChar E p := ExpChar.prime Fact.out
  obtain ⟨i, y, hy⟩ := (mem_perfectClosure_iff_pow_mem p).1 hpc
  have hi : c ^ p ^ i ∈ E := by rw [← hy]; exact y.2
  have : CharP (separableClosure F Ω) p := RingHom.charP _ (algebraMap _ Ω).injective p
  have : ExpChar (separableClosure F Ω) p := ExpChar.prime Fact.out
  obtain ⟨n, z, hz⟩ := IsPurelyInseparable.pow_mem (F := separableClosure F Ω) (E := Ω) (q := p)
    (x := c ^ p ^ i)
  refine ⟨i + n, ?_, ?_⟩
  · rw [pow_add, pow_mul]
    exact pow_mem hi _
  · rw [pow_add, pow_mul, ← hz]
    exact z.2

theorem finite_ratfunc_extension_structure {k' Ω : Type} [Field k'] [Field Ω] [Algebra (RatFunc k') Ω]
    [Algebra (Polynomial k') Ω] [IsScalarTower (Polynomial k') (RatFunc k') Ω]
    (K : IntermediateField (RatFunc k') Ω) [FiniteDimensional (RatFunc k') K]
    [Algebra.IsSeparable (RatFunc k') K] :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → Ω), (∀ x, g x ∈ K ∧ IsIntegral (Polynomial k') (g x)) ∧
      ∀ z ∈ K, IsIntegral (Polynomial k') z →
        ∃ f : ι → Polynomial k', z = ∑ x, algebraMap (Polynomial k') Ω (f x) * g x := by
  classical
  let C := integralClosure (Polynomial k') K
  have hfin : Module.Finite (Polynomial k') C :=
    IsIntegralClosure.finite (Polynomial k') (RatFunc k') K C
  obtain ⟨G, hG⟩ := hfin.fg_top
  have : IsScalarTower (Polynomial k') K Ω := IsScalarTower.of_algebraMap_eq (fun P => by
    rw [IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') K,
      ← IsScalarTower.algebraMap_apply (RatFunc k') K Ω,
      ← IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') Ω])
  have hiff : ∀ z : K, IsIntegral (Polynomial k') (z : Ω) ↔ IsIntegral (Polynomial k') z :=
    fun z => isIntegral_algHom_iff (IsScalarTower.toAlgHom (Polynomial k') K Ω)
      (algebraMap K Ω).injective
  refine ⟨{x // x ∈ G}, Finset.fintypeCoeSort G, fun x => ((x.1 : K) : Ω),
    fun x => ⟨(x.1 : K).2, (hiff _).2 x.1.2⟩, ?_⟩
  intro z hlo_158 hz
  let w : C := ⟨⟨z, hlo_158⟩, (hiff ⟨z, hlo_158⟩).1 hz⟩
  have hw : w ∈ Submodule.span (Polynomial k') (G : Set C) := by rw [hG]; trivial
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hw
  let ρ : C →+* Ω := (algebraMap K Ω).comp (algebraMap C K)
  have hρ : ∀ P, ρ (algebraMap (Polynomial k') C P) = algebraMap (Polynomial k') Ω P := fun P => by
    simp only [ρ, RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply (Polynomial k') C K,
      ← IsScalarTower.algebraMap_apply (Polynomial k') K Ω]
  have hsum : ∑ g ∈ G, algebraMap (Polynomial k') Ω (f g) * ((g : K) : Ω) = z := by
    have := congrArg ρ hf
    rw [map_sum] at this
    simp only [Algebra.smul_def, map_mul, hρ] at this
    exact this
  refine ⟨fun x => f x.1, ?_⟩
  rw [← hsum, ← Finset.sum_coe_sort G]

theorem exists_stabilizer_fixed_realization (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (s : Set (field_extension_type k)) (hs : s.Finite) :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → field_extension_type k),
      (∀ x, g x ∈ finite_place_subring (exists_complex_lattice_realization k) ∧ ∀ σ ∈ pointwise_stabilizer_1 s, σ (g x) = g x) ∧
      ∀ c : field_extension_type k, (∀ σ ∈ pointwise_stabilizer_1 s, σ c = c) →
        (∃ j : ℕ, exists_complex_lattice_realization k ^ j * c ∈ finite_place_subring (exists_complex_lattice_realization k)) →
        ∃ i J : ℕ, ∃ f : ι → Polynomial (algebraicClosure k (field_extension_type k)),
          exists_complex_lattice_realization k ^ J * c ^ p ^ i = ∑ x, (f x).eval₂
            (algebraMap (algebraicClosure k (field_extension_type k)) (field_extension_type k)) (exists_complex_lattice_realization k) * g x := by
  classical
  let k' := algebraicClosure k (field_extension_type k)
  have h_loc_4917 : ∀ c : k', IsAlgebraic k (c : field_extension_type k) := fun c => mem_algebraicClosure_iff.1 c.2
  have h_loc_11291 : ∀ (u : field_extension_type k) (c : k'), (c : field_extension_type k) ∈ finite_place_subring u := fun u c =>
    ((h_loc_4917 c).isIntegral).tower_top
  have exists_spanning_coordinates : Transcendental k (exists_complex_lattice_realization k) := by
    unfold exists_complex_lattice_realization
    rw [transcendental_algebraMap_iff (algebraMap (RatFunc k) (field_extension_type k)).injective]
    exact RatFunc.transcendental_X
  have exc_101 : exists_complex_lattice_realization k ≠ 0 := exists_spanning_coordinates.ne_zero
  have h_le_4480 : Transcendental k' (exists_complex_lattice_realization k) := fun h => exists_spanning_coordinates (h.restrictScalars k)
  let base_change_morphism : Polynomial k' →+* field_extension_type k :=
    Polynomial.eval₂RingHom (algebraMap k' (field_extension_type k)) (exists_complex_lattice_realization k)
  have h_le_170 : nonZeroDivisors (Polynomial k') ≤ (nonZeroDivisors (field_extension_type k)).comap base_change_morphism := by
    intro P hP
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    have hP' : P ≠ 0 := nonZeroDivisors.ne_zero hP
    intro h0
    exact h_le_4480 ⟨P, hP', by rw [Polynomial.aeval_def]; exact h0⟩
  let φ : RatFunc k' →+* field_extension_type k := RatFunc.liftRingHom base_change_morphism h_le_170
  let h_loc_19442 : Algebra (RatFunc k') (field_extension_type k) := φ.toAlgebra
  let iA : Algebra (Polynomial k') (field_extension_type k) :=
    (φ.comp (algebraMap (Polynomial k') (RatFunc k'))).toAlgebra
  have : IsScalarTower (Polynomial k') (RatFunc k') (field_extension_type k) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hA : ∀ P : Polynomial k', algebraMap (Polynomial k') (field_extension_type k) P =
      Polynomial.eval₂ (algebraMap k' (field_extension_type k)) (exists_complex_lattice_realization k) P := fun P =>
    RatFunc.liftRingHom_algebraMap base_change_morphism h_le_170 P
  have hAC : ∀ c : k', algebraMap (Polynomial k') (field_extension_type k) (Polynomial.C c) = c := fun c => by
    rw [hA, Polynomial.eval₂_C]; rfl
  have h_le_5470 : algebraMap (Polynomial k') (field_extension_type k) Polynomial.X = exists_complex_lattice_realization k := by
    rw [hA, Polynomial.eval₂_X]
  let ψ : RatFunc k →+* RatFunc k' := RatFunc.liftRingHom
    ((algebraMap (Polynomial k') (RatFunc k')).comp (Polynomial.mapRingHom (algebraMap k k'))) (by
      intro P hP
      rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
      have hP' : P ≠ 0 := nonZeroDivisors.ne_zero hP
      rw [RingHom.comp_apply, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
      rw [Polynomial.coe_mapRingHom, Polynomial.map_eq_zero_iff (algebraMap k k').injective]
      exact hP')
  have hcomp : (algebraMap (RatFunc k') (field_extension_type k)).comp ψ =
      (RingHom.id (field_extension_type k)).comp (algebraMap (RatFunc k) (field_extension_type k)) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k))
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, ψ, RatFunc.liftRingHom_algebraMap, Polynomial.coe_mapRingHom,
        Polynomial.map_C, RingHom.id_apply]
      rw [← IsScalarTower.algebraMap_apply, hAC]
      change _ = algebraMap (RatFunc k) (field_extension_type k)
        (algebraMap (Polynomial k) (RatFunc k) (algebraMap k (Polynomial k) a))
      rw [← IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k),
        ← IsScalarTower.algebraMap_apply k (RatFunc k) (field_extension_type k)]
      rfl
    · simp only [RingHom.comp_apply, ψ, RatFunc.liftRingHom_algebraMap, Polynomial.coe_mapRingHom,
        Polynomial.map_X, RingHom.id_apply]
      rw [← IsScalarTower.algebraMap_apply, h_le_5470, RatFunc.algebraMap_X]
      rfl
  have halg : Algebra.IsAlgebraic (RatFunc k') (field_extension_type k) := ⟨fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := RatFunc k) x).ringHom_of_comp_eq ψ (RingHom.id _)
      ψ.injective hcomp⟩
  have h_loc_17783 : ∀ σ ∈ pointwise_stabilizer_1 s, ∀ y ∈ insert (exists_complex_lattice_realization k) s ∪ {x | IsAlgebraic k x}, σ y = y :=
    fun σ hσ y hy => by
      have := (mem_fixingSubgroup_iff _).1 hσ y hy
      rwa [AlgEquiv.smul_def] at this
  let E : IntermediateField (RatFunc k') (field_extension_type k) := IntermediateField.adjoin (RatFunc k') s
  have h_loc_23507 : ∀ c : k', (c : field_extension_type k) ∈ E := fun c => by
    rw [← hAC c, IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') (field_extension_type k)]
    exact E.algebraMap_mem _
  have h_mem_58 : exists_complex_lattice_realization k ∈ E := by
    rw [← h_le_5470, IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') (field_extension_type k)]
    exact E.algebraMap_mem _
  have h_le_329 : s ⊆ E := IntermediateField.subset_adjoin _ _
  have h_loc_9290 : ∀ σ ∈ pointwise_stabilizer_1 s, ∀ x : RatFunc k',
      σ (algebraMap (RatFunc k') (field_extension_type k) x) = algebraMap (RatFunc k') (field_extension_type k) x := by
    intro σ hσ x
    have h : ((σ : field_extension_type k ≃ₐ[k] field_extension_type k) : field_extension_type k →+* field_extension_type k).comp φ = φ := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k'))
      apply Polynomial.ringHom_ext
      · intro c
        change σ (algebraMap (Polynomial k') (field_extension_type k) (Polynomial.C c)) =
          algebraMap (Polynomial k') (field_extension_type k) (Polynomial.C c)
        rw [hAC]
        exact h_loc_17783 σ hσ _ (Or.inr (h_loc_4917 c))
      · change σ (algebraMap (Polynomial k') (field_extension_type k) Polynomial.X) =
          algebraMap (Polynomial k') (field_extension_type k) Polynomial.X
        rw [h_le_5470]
        exact h_loc_17783 σ hσ _ (Or.inl (Set.mem_insert _ _))
    exact RingHom.congr_fun h x
  have h_loc_14287 : ∀ σ ∈ pointwise_stabilizer_1 s, ∀ x ∈ E, σ x = x := by
    intro σ hσ x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact h_loc_17783 σ hσ x (Or.inl (Set.mem_insert_of_mem _ hx))
    | algebraMap x => exact h_loc_9290 σ hσ x
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  let K : IntermediateField (RatFunc k') (field_extension_type k) :=
    E ⊓ separableClosure (RatFunc k') (field_extension_type k)
  have h_loc_1907 : K ≤ E := inf_le_left
  have : CharP (field_extension_type k) p := charP_of_injective_algebraMap (algebraMap k (field_extension_type k)).injective p
  have h_loc_19729 : ∀ c : field_extension_type k, (∀ σ ∈ pointwise_stabilizer_1 s, σ c = c) → ∃ i : ℕ, c ^ p ^ i ∈ K := by
    intro c hc
    refine exists_frobenius_pow_mem_inf p E c (fun σ => ?_)
    let τ : field_extension_type k ≃ₐ[k] field_extension_type k := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun a => by
      have ha : algebraMap k (field_extension_type k) a ∈ E := h_loc_23507 (algebraMap k k' a)
      exact σ.commutes ⟨_, ha⟩)
    have hτ : τ ∈ pointwise_stabilizer_1 s := (mem_fixingSubgroup_iff _).2 (fun y hy => by
      rw [AlgEquiv.smul_def]
      have h_loc_18099 : y ∈ E := by
        rcases hy with hy | hy
        · rcases hy with rfl | hy
          · exact h_mem_58
          · exact h_le_329 hy
        · exact h_loc_23507 ⟨y, mem_algebraicClosure_iff.2 hy⟩
      exact σ.commutes ⟨y, h_loc_18099⟩)
    exact hc τ hτ
  have : Finite s := hs.to_subtype
  have : FiniteDimensional (RatFunc k') E := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have : FiniteDimensional (RatFunc k') K := FiniteDimensional.of_injective
    (IntermediateField.inclusion h_loc_1907).toLinearMap (IntermediateField.inclusion h_loc_1907).injective
  have : Algebra.IsSeparable (RatFunc k') K :=
    ⟨fun x => IsSeparable.of_algHom _ K.val (x.2.2 : IsSeparable _ _)⟩
  have h_mem_796 : exists_complex_lattice_realization k ∈ finite_place_subring (exists_complex_lattice_realization k) :=
    integral_of_mem_adjoin (Algebra.self_mem_adjoin_singleton k (exists_complex_lattice_realization k))
  have backward_orbit_weight_2 : exists_complex_lattice_realization k ∈ K := by
    rw [← h_le_5470, IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') (field_extension_type k)]
    exact K.algebraMap_mem _
  have h_loc_3218 : ∀ y : field_extension_type k, IsIntegral (Polynomial k') y → y ∈ finite_place_subring (exists_complex_lattice_realization k) := by
    rintro y ⟨P, h_loc_542, h_loc_15097⟩
    refine is_integral_of_monic_integral_coeffs (P.map (algebraMap (Polynomial k') (field_extension_type k))) (h_loc_542.map _)
      (by rw [Polynomial.eval_map]; exact h_loc_15097) ?_
    intro n
    show _ ∈ finite_place_subring (exists_complex_lattice_realization k)
    rw [Polynomial.coeff_map, hA, Polynomial.eval₂_eq_sum_range]
    exact sum_mem (fun m _ => mul_mem (h_loc_11291 _ _) (pow_mem h_mem_796 _))
  have height_linear_forms_le : ∀ y ∈ finite_place_subring (exists_complex_lattice_realization k), IsIntegral (Polynomial k') y := by
    rintro y ⟨P, h_loc_542, h_loc_15097⟩
    refine is_integral_of_monic_integral_coeffs (P.map (algebraMap (Algebra.adjoin k {exists_complex_lattice_realization k}) (field_extension_type k)))
      (h_loc_542.map _) (by rw [Polynomial.eval_map]; exact h_loc_15097) ?_
    intro n
    rw [Polynomial.coeff_map]
    have h2 : ∀ z ∈ Algebra.adjoin k {exists_complex_lattice_realization k}, IsIntegral (Polynomial k') z := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem x hx =>
        rw [Set.mem_singleton_iff] at hx
        rw [hx, ← h_le_5470]
        exact isIntegral_algebraMap
      | algebraMap r =>
        have e : algebraMap k (field_extension_type k) r =
            algebraMap (Polynomial k') (field_extension_type k) (Polynomial.C (algebraMap k k' r)) := by
          rw [hAC]; rfl
        rw [e]
        exact isIntegral_algebraMap
      | add x y _ _ hx hy => exact hx.add hy
      | mul x y _ _ hx hy => exact hx.mul hy
    exact h2 _ (P.coeff n).2
  obtain ⟨ι, hι, g, hg, hlo_136⟩ := finite_ratfunc_extension_structure K
  refine ⟨ι, hι, g, fun x => ⟨h_loc_3218 _ (hg x).2, fun σ hσ => h_loc_14287 σ hσ _ (h_loc_1907 (hg x).1)⟩, ?_⟩
  rintro c hc ⟨j, hj⟩
  obtain ⟨i, h_le_8713⟩ := h_loc_19729 c hc
  have hint : exists_complex_lattice_realization k ^ (j * p ^ i) * c ^ p ^ i ∈ finite_place_subring (exists_complex_lattice_realization k) := by
    rw [pow_mul, ← mul_pow]
    exact pow_mem hj _
  obtain ⟨f, hf⟩ := hlo_136 _ (mul_mem (pow_mem backward_orbit_weight_2 _) h_le_8713) (height_linear_forms_le _ hint)
  refine ⟨i, j * p ^ i, f, ?_⟩
  rw [hf]
  exact Finset.sum_congr rfl (fun x _ => by rw [hA])

theorem valuation_extension_condition_holds_17 : fixed_difference_frobenius_decomposition := by
  intro k _ p _ _ s hs
  classical
  obtain ⟨ι, _, g, hg, h_loc_10644⟩ := exists_stabilizer_fixed_realization k p s hs
  let k' := algebraicClosure k (field_extension_type k)
  have h_loc_4917 : ∀ c : k', IsAlgebraic k (c : field_extension_type k) := fun c => mem_algebraicClosure_iff.1 c.2
  have h_loc_11291 : ∀ (u : field_extension_type k) (c : k'), (c : field_extension_type k) ∈ finite_place_subring u := fun u c =>
    ((h_loc_4917 c).isIntegral).tower_top
  have exc_101 : exists_complex_lattice_realization k ≠ 0 := by
    unfold exists_complex_lattice_realization
    rw [ne_eq, map_eq_zero_iff _ (algebraMap (RatFunc k) (field_extension_type k)).injective]
    exact RatFunc.X_ne_zero
  have h_loc_17783 : ∀ σ ∈ pointwise_stabilizer_1 s, ∀ y ∈ insert (exists_complex_lattice_realization k) s ∪ {x | IsAlgebraic k x}, σ y = y :=
    fun σ hσ y hy => by
      have := (mem_fixingSubgroup_iff _).1 hσ y hy
      rwa [AlgEquiv.smul_def] at this
  have h_mem_796 : exists_complex_lattice_realization k ∈ finite_place_subring (exists_complex_lattice_realization k) :=
    integral_of_mem_adjoin (Algebra.self_mem_adjoin_singleton k (exists_complex_lattice_realization k))
  have h_mem_740 : (exists_complex_lattice_realization k)⁻¹ ∈ finite_place_subring (exists_complex_lattice_realization k)⁻¹ :=
    integral_of_mem_adjoin (Algebra.self_mem_adjoin_singleton k (exists_complex_lattice_realization k)⁻¹)
  have h_le_3292 : ∀ x, ∃ N : ℕ, (exists_complex_lattice_realization k)⁻¹ ^ N * g x ∈ finite_place_subring (exists_complex_lattice_realization k)⁻¹ := fun x =>
    exists_pow_mul_mem_finite_place_subring (inv_ne_zero exc_101) (by rw [inv_inv]; exact (hg x).1)
  choose Nf h_loc_23878 using h_le_3292
  let N := Finset.univ.sup Nf
  let v : Finset (field_extension_type k) :=
    (Finset.univ ×ˢ Finset.range N).image (fun xl => (exists_complex_lattice_realization k)⁻¹ ^ xl.2 * g xl.1)
  refine ⟨v, ?_⟩
  let Num_100 : Submodule k' (field_extension_type k) :=
    { carrier := {z | ∃ a ∈ finite_place_subring (exists_complex_lattice_realization k), ∃ a' ∈ finite_place_subring (exists_complex_lattice_realization k)⁻¹,
        (∀ σ ∈ pointwise_stabilizer_1 s, σ a = a) ∧ z - a - a' ∈ Submodule.span k' (v : Set (field_extension_type k))}
      add_mem' := by
        rintro map_zeta_ratio_inv_action determinant_product_equations_of_fintype ⟨a1, harnack_imaginary_part, h_le_2793, h_le_3927, number_field_polynomial_4, h1⟩ ⟨a2, polynomial_differentiation, a2', h_loc_25168, double_block_equiv_1, h2⟩
        refine ⟨a1 + a2, add_mem harnack_imaginary_part polynomial_differentiation, h_le_2793 + a2', add_mem h_le_3927 h_loc_25168,
          fun σ hσ => by rw [map_add, number_field_polynomial_4 σ hσ, double_block_equiv_1 σ hσ], ?_⟩
        have e : map_zeta_ratio_inv_action + determinant_product_equations_of_fintype - (a1 + a2) - (h_le_2793 + a2') = (map_zeta_ratio_inv_action - a1 - h_le_2793) + (determinant_product_equations_of_fintype - a2 - a2') := by ring
        rw [e]
        exact add_mem h1 h2
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, fun σ _ => map_zero σ, by simp⟩
      smul_mem' := by
        rintro c z ⟨a, ha, a', ha', hE, h⟩
        refine ⟨c • a, ?_, c • a', ?_, fun σ hσ => ?_, ?_⟩
        · rw [Algebra.smul_def]; exact mul_mem (h_loc_11291 _ c) ha
        · rw [Algebra.smul_def]; exact mul_mem (h_loc_11291 _ c) ha'
        · have h1 : σ (algebraMap k' (field_extension_type k) c) = algebraMap k' (field_extension_type k) c :=
            h_loc_17783 σ hσ _ (Or.inr (h_loc_4917 c))
          rw [Algebra.smul_def, map_mul, h1, hE σ hσ]
        · rw [← smul_sub, ← smul_sub]; exact Submodule.smul_mem _ c h }
  have h_loc_21843 : ∀ z, z ∈ Num_100 ↔ ∃ a ∈ finite_place_subring (exists_complex_lattice_realization k), ∃ a' ∈ finite_place_subring (exists_complex_lattice_realization k)⁻¹,
      (∀ σ ∈ pointwise_stabilizer_1 s, σ a = a) ∧ z - a - a' ∈ Submodule.span k' (v : Set (field_extension_type k)) :=
    fun z => Iff.rfl
  have hmono : ∀ x, ∀ e : ℤ, (exists_complex_lattice_realization k) ^ e * g x ∈ Num_100 := by
    intro x e
    have h_loc_6434 : Nf x ≤ N := Finset.le_sup (Finset.mem_univ x)
    rcases le_or_gt 0 e with he | he
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le he
      rw [zpow_natCast]
      refine (h_loc_21843 _).2 ⟨exists_complex_lattice_realization k ^ m * g x, mul_mem (pow_mem h_mem_796 _) (hg x).1, 0, zero_mem _,
        fun σ hσ => ?_, by simp⟩
      rw [map_mul, map_pow, h_loc_17783 σ hσ _ (Or.inl (Set.mem_insert _ _)), (hg x).2 σ hσ]
    · obtain ⟨l, hl⟩ := Int.exists_eq_neg_ofNat (le_of_lt he)
      have e1 : exists_complex_lattice_realization k ^ e * g x = (exists_complex_lattice_realization k)⁻¹ ^ l * g x := by
        rw [hl, zpow_neg, zpow_natCast, inv_pow]
      rw [e1]
      rcases lt_or_ge l N with h_ne_zero_180 | h_ne_zero_180
      · refine (h_loc_21843 _).2 ⟨0, zero_mem _, 0, zero_mem _, fun σ _ => map_zero σ, ?_⟩
        rw [sub_zero, sub_zero]
        apply Submodule.subset_span
        exact Finset.mem_coe.2 (Finset.mem_image.2
          ⟨(x, l), Finset.mem_product.2 ⟨Finset.mem_univ x, Finset.mem_range.2 h_ne_zero_180⟩, rfl⟩)
      · refine (h_loc_21843 _).2 ⟨0, zero_mem _, (exists_complex_lattice_realization k)⁻¹ ^ l * g x, ?_, fun σ _ => map_zero σ,
          by simp⟩
        have e2 : (exists_complex_lattice_realization k)⁻¹ ^ l * g x = (exists_complex_lattice_realization k)⁻¹ ^ (l - Nf x) * ((exists_complex_lattice_realization k)⁻¹ ^ Nf x * g x) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_trans h_loc_6434 h_ne_zero_180)]
        rw [e2]
        exact mul_mem (pow_mem h_mem_740 _) (h_loc_23878 x)
  have h_loc_5629 : ∀ x, ∀ J : ℕ, ∀ P : Polynomial k',
      ((exists_complex_lattice_realization k) ^ J)⁻¹ * P.eval₂ (algebraMap k' (field_extension_type k)) (exists_complex_lattice_realization k) * g x ∈ Num_100 := by
    intro x J P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [Polynomial.eval₂_add, mul_add, add_mul]; exact add_mem hP hQ
    | monomial n c =>
      have e : ((exists_complex_lattice_realization k) ^ J)⁻¹ * (Polynomial.monomial n c).eval₂ (algebraMap k' (field_extension_type k))
          (exists_complex_lattice_realization k) * g x = c • ((exists_complex_lattice_realization k) ^ ((n : ℤ) - J) * g x) := by
        rw [Polynomial.eval₂_monomial, zpow_sub₀ exc_101, zpow_natCast, zpow_natCast,
          Algebra.smul_def, div_eq_mul_inv]
        ring
      rw [e]
      exact Num_100.smul_mem c (hmono x _)
  intro y hy y' hy' hfix
  obtain ⟨j, hj⟩ := exists_pow_mul_mem_finite_place_subring exc_101 hy'
  have hj' : exists_complex_lattice_realization k ^ j * (y - y') ∈ finite_place_subring (exists_complex_lattice_realization k) := by
    rw [mul_sub]
    exact sub_mem (mul_mem (pow_mem h_mem_796 _) hy) hj
  obtain ⟨i, J, f, hsum⟩ := h_loc_10644 (y - y') hfix ⟨j, hj'⟩
  have h_mem_1870 : (y - y') ^ p ^ i ∈ Num_100 := by
    have e : (y - y') ^ p ^ i = ((exists_complex_lattice_realization k) ^ J)⁻¹ * (exists_complex_lattice_realization k ^ J * (y - y') ^ p ^ i) := by
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ exc_101), one_mul]
    rw [e, hsum, Finset.mul_sum]
    exact sum_mem (fun x _ => by rw [← mul_assoc]; exact h_loc_5629 x J (f x))
  obtain ⟨a, ha, a', ha', period_pairing_add_left_1, hlo_136⟩ := (h_loc_21843 _).1 h_mem_1870
  exact ⟨i, a, ha, a', ha', period_pairing_add_left_1, hlo_136⟩

end w_arith.AbelianHeights_1.WeierstrassModelHeights
