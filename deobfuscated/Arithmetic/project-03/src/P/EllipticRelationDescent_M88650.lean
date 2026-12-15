import P.ExistsComplexLatticeRealization_M71681

noncomputable section

namespace w_arith.AbelianHeights_1.WeierstrassModelHeights

open Function

namespace valuation_extension_condition_holds_15

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

omit [Fact p.Prime] in
theorem extension_char_prime : CharP (field_extension_type k) p :=
  charP_of_injective_algebraMap (algebraMap k (field_extension_type k)).injective p

theorem algebraic_mem_finite_place_subring (u : field_extension_type k) {x : field_extension_type k} (hx : IsAlgebraic k x) :
    x ∈ finite_place_subring u :=
  hx.isIntegral.tower_top

theorem stabilizer_fixes_algebraic {s : Set (field_extension_type k)} (σ : pointwise_stabilizer_1 s) {x : field_extension_type k}
    (hx : IsAlgebraic k x) : σ.1 x = x := by
  have h : σ.1 ∈ fixingSubgroup (field_extension_type k ≃ₐ[k] field_extension_type k)
      (insert (exists_complex_lattice_realization k) s ∪ {x | IsAlgebraic k x}) := σ.2
  have := (mem_fixingSubgroup_iff _).mp h x (Or.inr hx)
  rwa [AlgEquiv.smul_def] at this

theorem elliptic_relation_descent (algebraic_relation_of_cofinite_specializations : absolute_value_valuation_compatibility_1) (wedge_derivative_formula : finite_counting_condition_1) {s : Set (field_extension_type k)}
    (v : Finset (field_extension_type k))
    (wed_100 : ∀ y ∈ finite_place_subring (exists_complex_lattice_realization k), ∀ y' ∈ finite_place_subring (exists_complex_lattice_realization k)⁻¹,
      (∀ σ ∈ pointwise_stabilizer_1 s, σ (y - y') = y - y') → ∃ i : ℕ, ∃ a ∈ finite_place_subring (exists_complex_lattice_realization k),
        ∃ a' ∈ finite_place_subring (exists_complex_lattice_realization k)⁻¹, (∀ σ ∈ pointwise_stabilizer_1 s, σ a = a) ∧
          (y - y') ^ p ^ i - a - a' ∈
            Submodule.span (algebraicClosure k (field_extension_type k)) (v : Set (field_extension_type k)))
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (χ : ι → (pointwise_stabilizer_1 s →* Multiplicative (ZMod p)))
    (hχ : ∀ j, valuation_subfield_element_condition (χ j)) (τ : ι → pointwise_stabilizer_1 s)
    (hτ : ∀ i j, (χ j (τ i)).toAdd = if i = j then 1 else 0) :
    Fintype.card ι ≤ v.card := by
  have := extension_char_prime (k := k) (p := p)
  choose y hy h_ne_zero_35 using fun j => wedge_derivative_formula k p s (χ j) (exists_complex_lattice_realization k) (Or.inl rfl) (hχ j)
  choose y' hy' h_arg_9922 using fun j => wedge_derivative_formula k p s (χ j) (exists_complex_lattice_realization k)⁻¹ (Or.inr rfl) (hχ j)
  have hfix : ∀ j, ∀ σ ∈ pointwise_stabilizer_1 s, σ (y j - y' j) = y j - y' j := by
    intro j σ hσ
    have h1 := h_ne_zero_35 j ⟨σ, hσ⟩
    have h2 := h_arg_9922 j ⟨σ, hσ⟩
    dsimp only at h1 h2
    rw [map_sub]
    linear_combination h1 - h2
  choose i a ha a' ha' h_le_1893 hw using fun j => wed_100 (y j) (hy j) (y' j) (hy' j) (hfix j)
  by_contra h_loc_6654
  have hlt := not_le.mp h_loc_6654
  have hnot : ¬ LinearIndependent (algebraicClosure k (field_extension_type k))
      (fun j => (⟨_, hw j⟩ : Submodule.span (algebraicClosure k (field_extension_type k))
        (v : Set (field_extension_type k)))) := by
    intro hli
    have h1 := hli.fintype_card_le_finrank
    have h2 := finrank_span_finset_le_card (R := algebraicClosure k (field_extension_type k)) v
    exact absurd (h1.trans h2) (not_le.mpr hlt)
  obtain ⟨g, hg, eventually_eq_of_equal_invariants, hj0⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have hg' : ∑ j, (g j : field_extension_type k) * ((y j - y' j) ^ p ^ i j - a j - a' j) = 0 := by
    have := congrArg Subtype.val hg
    simpa [Submodule.coe_sum, Algebra.smul_def] using this
  set c := ∑ j, (g j : field_extension_type k) * (y j ^ p ^ i j - a j) with hc
  have hc' : c = ∑ j, (g j : field_extension_type k) * (y' j ^ p ^ i j + a' j) := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hg']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sub_pow_char_pow]
    ring
  have h_loc_1020 : ∀ j, IsAlgebraic k (g j : field_extension_type k) := fun j => mem_algebraicClosure_iff.mp (g j).2
  have h_loc_24499 : c ∈ finite_place_subring (exists_complex_lattice_realization k) :=
    Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (algebraic_mem_finite_place_subring _ (h_loc_1020 j))
      (Subalgebra.sub_mem _ (Subalgebra.pow_mem _ (hy j) _) (ha j))
  have h_loc_13642 : c ∈ finite_place_subring (exists_complex_lattice_realization k)⁻¹ := by
    rw [hc']
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _
      (algebraic_mem_finite_place_subring _ (h_loc_1020 j))
      (Subalgebra.add_mem _ (Subalgebra.pow_mem _ (hy' j) _) (ha' j))
  have h_cont_80 := stabilizer_fixes_algebraic (τ eventually_eq_of_equal_invariants) (algebraic_relation_of_cofinite_specializations k c h_loc_24499 h_loc_13642)
  have exists_square_parameter_configuration : ∀ j, (τ eventually_eq_of_equal_invariants).1 (y j) = y j + if eventually_eq_of_equal_invariants = j then 1 else 0 := by
    intro j
    have h := h_ne_zero_35 j (τ eventually_eq_of_equal_invariants)
    rw [hτ] at h
    split_ifs at h ⊢ with hj
    · simp only [ZMod.val_one, Nat.cast_one] at h
      linear_combination h
    · simp only [ZMod.val_zero, Nat.cast_zero] at h
      linear_combination h
  have e : ∀ j, (τ eventually_eq_of_equal_invariants).1 ((g j : field_extension_type k) * (y j ^ p ^ i j - a j)) =
      (g j : field_extension_type k) * (y j ^ p ^ i j - a j) + if eventually_eq_of_equal_invariants = j then (g j : field_extension_type k) else 0 := by
    intro j
    rw [map_mul, map_sub, map_pow, exists_square_parameter_configuration, stabilizer_fixes_algebraic (τ eventually_eq_of_equal_invariants) (h_loc_1020 j), h_le_1893 j _ (τ eventually_eq_of_equal_invariants).2,
      add_pow_char_pow]
    split_ifs <;> simp [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    ring
  have homogeneous_component_mem_move : (τ eventually_eq_of_equal_invariants).1 c = c + (g eventually_eq_of_equal_invariants : field_extension_type k) := by
    rw [hc, map_sum, Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib,
      Finset.sum_ite_eq]
    simp
  have h0 : (g eventually_eq_of_equal_invariants : field_extension_type k) = 0 := by
    have := homogeneous_component_mem_move.symm.trans h_cont_80
    simpa using this
  exact hj0 (by simpa using h0)

end valuation_extension_condition_holds_15

open valuation_extension_condition_holds_15 in
theorem valuation_extension_condition_holds_15 : valuation_extension_condition_203 := by
  intro algebraic_relation_of_cofinite_specializations wedge_derivative_formula h_loc_17920 k _ p _ _ s hs
  obtain ⟨v, wed_100⟩ := h_loc_17920 k p s hs
  refine ⟨p ^ v.card, fun M _ χ hp hχ => ?_⟩
  classical
  let H := χ.range
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ x : Additive H, p • x = 0 := by
    intro x
    obtain ⟨σ, hσ⟩ := MonoidHom.mem_range.mp (Additive.toMul x).2
    apply Additive.toMul.injective
    apply Subtype.ext
    simp only [toMul_nsmul, toMul_zero, SubgroupClass.coe_pow, OneMemClass.coe_one, ← hσ, hp σ]
  let _ : Module (ZMod p) (Additive H) := AddCommGroup.zmodModule parabolic_lie_automorphism_exp_of_nilpotent_ad
  have hind : ∀ t : Finset (Additive H),
      (LinearIndependent (ZMod p) fun i : t => (i : Additive H)) → t.card ≤ v.card := by
    intro t ht
    have ht' : LinearIndepOn (ZMod p) id (t : Set (Additive H)) := ht
    have hsub := ht'.subset_extend (Set.subset_univ _)
    let e : t → ↥(ht'.extend (Set.subset_univ _)) := fun x => ⟨x.1, hsub x.2⟩
    let ψ : t → (pointwise_stabilizer_1 s →* Multiplicative (ZMod p)) := fun x =>
      (AddMonoidHom.toMultiplicativeRight
        ((Module.Basis.extend ht').coord (e x)).toAddMonoidHom).comp χ.rangeRestrict
    choose τ hτ using fun x : t => χ.rangeRestrict_surjective (Additive.toMul x.1)
    have key := elliptic_relation_descent algebraic_relation_of_cofinite_specializations wedge_derivative_formula v wed_100 ψ ?_ τ ?_
    · simpa using key
    · intro x
      obtain ⟨⟨s', hs', h1⟩, h2⟩ := hχ
      refine ⟨⟨s', hs', fun σ hσ => ?_⟩, fun σ O hO hc => ?_⟩
      · have h : χ.rangeRestrict σ = 1 := Subtype.ext (by simpa using h1 σ hσ)
        simp only [ψ, MonoidHom.comp_apply, h, map_one]
      · have h : χ.rangeRestrict σ = 1 := Subtype.ext (by simpa using h2 σ O hO hc)
        simp only [ψ, MonoidHom.comp_apply, h, map_one]
    · intro x y
      simp only [ψ, MonoidHom.comp_apply, AddMonoidHom.toMultiplicativeRight_apply_apply,
        toAdd_ofAdd, LinearMap.toAddMonoidHom_coe, hτ x]
      have hb := Module.Basis.extend_apply_self ht' (e x)
      rw [show Additive.ofMul (Additive.toMul x.1) = ((e x : _) : Additive H) from rfl, ← hb,
        Module.Basis.coord_apply, Module.Basis.repr_self_apply]
      by_cases hxy : x = y
      · subst hxy
        simp
      · have eva_108 : e x ≠ e y := by
          intro h
          have h2 := congrArg Subtype.val h
          exact hxy (Subtype.ext h2)
        simp [hxy, eva_108]
  have hrank := rank_le hind
  have hlt : Module.rank (ZMod p) (Additive H) < Cardinal.aleph0 :=
    lt_of_le_of_lt hrank (Cardinal.natCast_lt_aleph0)
  have hmf : Module.Finite (ZMod p) (Additive H) :=
    (@Module.rank_lt_aleph0_iff (ZMod p) (Additive H) _ _ _ (Module.Free.of_divisionRing _ _)
      _).mp hlt
  have hfr := Module.finrank_le_of_rank_le hrank
  have hcard := @Module.natCard_eq_pow_finrank (ZMod p) (Additive H) _ _ _ hmf
  have : Finite (Additive H) := @Module.finite_of_finite (ZMod p) (Additive H) _ _ _ _ hmf
  have : Finite H := (inferInstance : Finite (Additive H))
  have hfin : (Set.range χ).Finite := by
    rw [← MonoidHom.coe_range]
    exact Set.toFinite _
  rw [← hfin.cast_ncard_eq, ← Nat.card_coe_set_eq, ← MonoidHom.coe_range]
  have hH : Nat.card (↥(χ.range : Set M)) = Nat.card (Additive H) := rfl
  rw [hH, hcard, Nat.card_zmod]
  exact_mod_cast Nat.pow_le_pow_right (Fact.out : p.Prime).pos hfr

end w_arith.AbelianHeights_1.WeierstrassModelHeights
