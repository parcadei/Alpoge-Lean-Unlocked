module
public import P.PolynomialFamilyHypothesis_M62118

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.ExplicitInequalities_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section Witt

variable {p : ℕ} [Fact p.Prime] {σ A B : Type} [CommRing A] [CommRing B]

private theorem witt_aeval_map (f : A →+* B) (y : WittCoordinateLift p σ A) (G : MvPolynomial σ ℤ) :
    aeval (WittCoordinateLift.map f y) G = WittVector.map f (aeval y G) := by
  have := DFunLike.congr_fun (comp_aeval y (WittVector.map (p := p) f).toIntAlgHom) G
  rw [AlgHom.comp_apply] at this
  exact this.symm

private theorem eval_witt_map {k : Type} [Field k] [Algebra k A] [Algebra k B] {dep : σ → ℕ}
    (f : A →ₐ[k] B) (y : WittCoordinateLift p σ A) (Q : Pol_101 k dep) :
    ev k dep (WittCoordinateLift.map (f : A →+* B) y) Q = f (ev k dep y Q) := by
  have := DFunLike.congr_fun (comp_aeval (fun v : RelationTerm dep => (y v.1.1).coeff v.1.2) f) Q
  simpa [ev, WittCoordinateLift.map, WittVector.map_coeff] using this.symm

private theorem differential_map_witt {𝒞 : Cone} {y : WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) A} (hy : 𝒞.DifferentialGenericPoint y)
    (f : A →+* B) : 𝒞.DifferentialGenericPoint (WittCoordinateLift.map f y) := by
  obtain ⟨hI, α, hα⟩ := hy
  refine ⟨fun G hG => by rw [witt_aeval_map, hI G hG, map_zero], α, ?_⟩
  rw [witt_aeval_map, WittVector.map_coeff]
  exact hα.map f

end Witt

private theorem weighted_homogeneous_subst {σ R M : Type} [CommSemiring R] [AddCommMonoid M]
    {w : σ → M} {φ : MvPolynomial σ R} (hφ : φ.IsWeightedHomogeneous w 0) (F : Polynomial R) :
    (Polynomial.aeval φ F).IsWeightedHomogeneous w 0 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
  rw [smul_eq_C_mul]
  simpa using (isWeightedHomogeneous_C w (F.coeff i)).mul (hφ.pow i)

private theorem lagrange_basis_mul_sub_eq_zero {k A : Type} [Field k] [DecidableEq k] [CommRing A]
    [Algebra k A] {s : Finset k} {ω : k} (hω : ω ∈ s) {r : A}
    (hr : Polynomial.aeval r (Lagrange.nodal s id) = 0) :
    Polynomial.aeval r (Lagrange.basis s id ω) * (r - algebraMap k A ω) = 0 := by
  have h : Lagrange.basis s id ω * (Polynomial.X - Polynomial.C ω) =
      Polynomial.C (Lagrange.nodalWeight s id ω) * Lagrange.nodal s id := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hω, ← Lagrange.nodal_erase_eq_nodal_div hω,
      Lagrange.nodal_eq_mul_nodal_erase hω, id]
    ring
  simpa [hr] using congrArg (Polynomial.aeval r) h

section Cone

variable {𝒞 : Cone} {k : Type} [Field k] {root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ}

private theorem aeval_relation_eq_zero_1 {A : Type} [CommRing A] [Algebra k A]
    {z : 𝒞.θ ⊕ 𝒞.η → A} {ω : k} (h : aeval z root = algebraMap k A ω) :
    ∀ G ∈ 𝒞.specialized_root_ideal root ω, aeval z G = 0 := by
  refine fun G hG => (Ideal.span_le.mpr ?_ : 𝒞.specialized_root_ideal root ω ≤ RingHom.ker (aeval z)) hG
  rw [Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub, aeval_C,
    ← algebraMap_int_eq, aeval_map_algebraMap, h, sub_self]

private theorem constant_coefficient_satisfies_relation {q : Polynomial ℤ} (h_mem_1049 : Polynomial.aeval root q ∈ 𝒞.I)
    {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (y : WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) A)
    (hy : ∀ G ∈ 𝒞.I, aeval y G = 0) :
    Polynomial.aeval (aeval (fun l => (y l).coeff 0) root) q = 0 := by
  have h := Polynomial.aeval_algHom_apply
    (WittVector.constantCoeff (p := p) (R := A)).toIntAlgHom (aeval y root) q
  rw [Polynomial.aeval_algHom_apply (aeval y) root q, hy _ h_mem_1049, map_zero] at h
  rw [← coeff_zero_aeval]
  exact h

end Cone

theorem auxiliary_polynomial_estimate_2 : weighted_degree_condition_7 := by
  classical
  intro 𝒞 p _ k _ _ root q g w c scaled_root_bound hq h_mem_1049 hsep h_loc_2874 D _ x hx
  have h_ne_zero_1187 : q.map (Int.castRingHom k) ≠ 0 := (hq.map _).ne_zero
  set s := (q.map (Int.castRingHom k)).roots.toFinset with hs
  have h_loc_3722 : Lagrange.nodal s id = q.map (Int.castRingHom k) := by
    rw [Lagrange.nodal_eq, Finset.prod_eq_multiset_prod, hs, Multiset.toFinset_val,
      (Polynomial.nodup_roots hsep).dedup]
    exact Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hq.map _)
      IsAlgClosed.card_roots_eq_natDegree
  have hmem : ∀ z : k, z ∈ s ↔ Polynomial.aeval z q = 0 := by
    intro z
    rw [hs, Multiset.mem_toFinset, Polynomial.mem_roots h_ne_zero_1187, Polynomial.IsRoot.def,
      ← algebraMap_int_eq, Polynomial.eval_map_algebraMap]
  choose P hPdeg h_arg_3374 h_loc_6093 using fun ω : s =>
    h_loc_2874 ω ((hmem ω).mp ω.2) {j // aeval (fun l => (x j l).coeff 0) root = (ω : k)}
      (fun j => x j.1) (fun j => hx j.1) fun j =>
        aeval_relation_eq_zero_1 (j.2.trans (Algebra.algebraMap_self_apply _).symm)
  set ρ : Pol_101 k 𝒞.depth := rename (constant_degree_atlas 𝒞) (map (Int.castRingHom k) root) with hρ
  have h_loc_17152 : ∀ (A : Type) [CommRing A] [Algebra k A] (y : WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) A),
      ev k 𝒞.depth y ρ = aeval (fun l => (y l).coeff 0) root := fun A _ _ y => by
    rw [hρ, eval_rename_constant_degree, ← algebraMap_int_eq, aeval_map_algebraMap]
  have h_loc_345 : ρ.IsWeightedHomogeneous (fun v => 𝒞.weighted_norm_mul_le v.1.1 * p ^ v.1.2) 0 :=
    rename_weighted_homogeneous p fun d hd =>
      scaled_root_bound fun h => hd (by rw [coeff_map, h, map_zero])
  have key : ∀ (A : Type) [CommRing A] [Algebra k A] (y : WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) A), 𝒞.DifferentialGenericPoint y →
      (∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) *
          ev k _ y (∑ ω : s, Polynomial.aeval ρ (Lagrange.basis s id ω) * P ω f) =
        (aeval y (𝒞.W f)).coeff 0 ^ (p * g) *
          ev k _ y (∑ ω : s, Polynomial.aeval ρ (Lagrange.basis s id ω) * P ω f')) ∧
      ∀ f (t : WittVector p A), t.coeff 0 = 1 →
        ev k _ (fun l => t ^ 𝒞.weighted_norm_mul_le l * y l)
            (∑ ω : s, Polynomial.aeval ρ (Lagrange.basis s id ω) * P ω f) =
          ev k _ y (∑ ω : s, Polynomial.aeval ρ (Lagrange.basis s id ω) * P ω f) := by
    intro A _ _ y hy
    set r := aeval (fun l => (y l).coeff 0) root with h_arg_1849
    have hr : Polynomial.aeval r (Lagrange.nodal s id) = 0 := by
      rw [h_loc_3722, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
      exact constant_coefficient_satisfies_relation h_mem_1049 y hy.1
    have com_102 : ∀ y' : WittCoordinateLift p (𝒞.θ ⊕ 𝒞.η) A,
        (fun l => (y' l).coeff 0) = (fun l => (y l).coeff 0) → ∀ f,
        ev k _ y' (∑ ω : s, Polynomial.aeval ρ (Lagrange.basis s id ω) * P ω f) =
        ∑ ω : s, Polynomial.aeval r (Lagrange.basis s id ω) * ev k _ y' (P ω f) := by
      intro y' hy' f
      simp only [map_sum, map_mul, ← Polynomial.aeval_algHom_apply, h_loc_17152, hy', ← h_arg_1849]
    have h_loc_5765 : ∀ ω : s, ∀ a : A,
        Ideal.Quotient.mk (Ideal.span {r - algebraMap k A ω}) a = 0 →
        Polynomial.aeval r (Lagrange.basis s id ω) * a = 0 := by
      intro ω a ha
      obtain ⟨c', rfl⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha)
      rw [mul_left_comm, lagrange_basis_mul_sub_eq_zero ω.2 hr, mul_zero]
    have hquot : ∀ ω : s,
        (∀ f f', Ideal.Quotient.mk (Ideal.span {r - algebraMap k A ω})
          ((aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev k _ y (P ω f) -
            (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev k _ y (P ω f')) = 0) ∧
        ∀ f (t : WittVector p A), t.coeff 0 = 1 →
          Ideal.Quotient.mk (Ideal.span {r - algebraMap k A ω})
            (ev k _ (fun l => t ^ 𝒞.weighted_norm_mul_le l * y l) (P ω f) - ev k _ y (P ω f)) = 0 := by
      intro ω
      set I := Ideal.span {r - algebraMap k A ω}
      set π := Ideal.Quotient.mkₐ k I
      have blo_104 : ∀ G ∈ 𝒞.specialized_root_ideal root (ω : k),
          aeval (fun l => (WittCoordinateLift.map (π : A →+* A ⧸ I) y l).coeff 0) G = 0 := by
        refine aeval_relation_eq_zero_1 ?_
        rw [← coeff_zero_aeval, witt_aeval_map, WittVector.map_coeff, coeff_zero_aeval, ← h_arg_1849,
          ← π.commutes]
        exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)
      obtain ⟨h1, h2⟩ := h_loc_6093 ω _ (WittCoordinateLift.map (π : A →+* A ⧸ I) y) (differential_map_witt hy _) blo_104
      refine ⟨fun f f' => ?_, fun f t ht => ?_⟩
      · have := h1 f f'
        rw [witt_aeval_map, witt_aeval_map, WittVector.map_coeff, WittVector.map_coeff, eval_witt_map,
          eval_witt_map] at this
        rw [← Ideal.Quotient.mkₐ_eq_mk k, map_sub, map_mul, map_mul, map_pow, map_pow]
        exact sub_eq_zero.mpr this
      · have := h2 f (WittVector.map (π : A →+* A ⧸ I) t)
          (by rw [WittVector.map_coeff, ht, map_one])
        have exists_ad_nilpotent_eigenvector_of_row_pairings : (fun l => WittVector.map (π : A →+* A ⧸ I) t ^ 𝒞.weighted_norm_mul_le l *
            WittCoordinateLift.map (π : A →+* A ⧸ I) y l) =
            WittCoordinateLift.map (π : A →+* A ⧸ I) (fun l => t ^ 𝒞.weighted_norm_mul_le l * y l) := by
          funext l
          simp [WittCoordinateLift.map]
        rw [exists_ad_nilpotent_eigenvector_of_row_pairings, eval_witt_map, eval_witt_map] at this
        rw [← Ideal.Quotient.mkₐ_eq_mk k, map_sub]
        exact sub_eq_zero.mpr this
    refine ⟨fun f f' => ?_, fun f t ht => ?_⟩
    · rw [com_102 y rfl, com_102 y rfl, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      linear_combination h_loc_5765 ω _ ((hquot ω).1 f f')
    · have h_loc_9611 : (fun l => (t ^ 𝒞.weighted_norm_mul_le l * y l).coeff 0) = fun l => (y l).coeff 0 :=
        funext fun l => coeff_zero_pow_mul ht _ _
      rw [com_102 _ h_loc_9611, com_102 y rfl]
      refine Finset.sum_congr rfl fun ω _ => ?_
      linear_combination h_loc_5765 ω _ ((hquot ω).2 f t ht)
  refine ⟨fun f => ∑ ω : s, Polynomial.aeval ρ (Lagrange.basis s id ω) * P ω f,
    fun f => ?_, fun f => ?_, fun j => ?_, fun A _ _ y hy => (key A y hy).1,
    fun A _ _ y hy => (key A y hy).2⟩
  · refine IsWeightedHomogeneous.sum _ _ _ fun ω _ => ?_
    simpa using (weighted_homogeneous_subst h_loc_345 _).mul (hPdeg ω f).1
  · refine Finset.sup_le fun d hd => ?_
    obtain ⟨ω, -, hd⟩ := Finset.mem_biUnion.mp (support_sum hd)
    exact (le_weightedTotalDegree _ hd).trans
      ((weighted_degree_mul_le_of_weight_zero (weighted_homogeneous_subst
        (rename_weight_zero _) _) _).trans (hPdeg ω f).2.2)
  · set r := aeval (fun l => (x j l).coeff 0) root
    have hj : r ∈ s := (hmem _).mpr (constant_coefficient_satisfies_relation h_mem_1049 (x j) (hx j).1)
    obtain ⟨f, hf⟩ := h_arg_3374 ⟨r, hj⟩ ⟨j, rfl⟩
    refine ⟨f, ?_⟩
    have exi_115 : ∀ ω : s, ev _ _ (x j) (Polynomial.aeval ρ (Lagrange.basis s id ω)) =
        (Lagrange.basis s id ω).eval r := fun ω => by
      rw [← Polynomial.aeval_algHom_apply, h_loc_17152]
      exact congrFun (Polynomial.coe_aeval_eq_eval _) _
    rw [map_sum, Finset.sum_eq_single ⟨r, hj⟩ ?_ (by simp)]
    · have h1 : (Lagrange.basis s id (⟨r, hj⟩ : s)).eval r = 1 :=
        Lagrange.eval_basis_self (Set.injOn_id _) hj
      rw [map_mul, exi_115, h1, one_mul]
      exact hf
    · intro ω _ hω
      have h0 : (Lagrange.basis s id ω).eval r = 0 :=
        Lagrange.eval_basis_of_ne (v := id) (j := r) (Subtype.coe_injective.ne hω) hj
      rw [map_mul, exi_115, h0, zero_mul]

end w_arith.AbelianHeights_1.ExplicitInequalities_1
