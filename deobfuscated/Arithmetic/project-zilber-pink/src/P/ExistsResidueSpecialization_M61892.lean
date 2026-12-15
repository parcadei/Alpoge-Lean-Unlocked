import P.FieldTowerDerivationPropertyOfUniformi_M11405

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicIntertwinerCompatibility.valuation_subring_predicate_condition
open IntegralExtensions Finset polynomial_ideal_degree_condition
variable {p : ℕ} [Fact p.Prime] {u u' : bounded_lattice_pairs_of_mem p} {e : PowerSeries u.W →+* ℂ} {t : ℕ → ℂ} {O : Subring ℂ} {s : ℂ →+* ℂ}
theorem algebraic_dependence_over_tower (F : ℕ → Subfield ℂ) (local_congruence_of_intertwining : Monotone F) (al : ∀ j (x : ℂ), IsAlgebraic (F j) x) [Algebra.IsAlgebraic ↥(⨆ j, F j) ℂ]
    (b : Finset ℂ) : ∀ᶠ j in Filter.atTop, ∀ z ∈ Subfield.closure (F j ∪ b : Set ℂ), z ∈ ⨆ j, F j → z ∈ F j := by
  have q : ∀ c : ↥(⨆ j, F j), ∀ᶠ j in Filter.atTop, c.1 ∈ F j := fun c =>
    ((Subfield.mem_iSup_of_directed local_congruence_of_intertwining.directed_le).1 c.2).elim fun i h => (Filter.eventually_ge_atTop i).mono fun j l => local_congruence_of_intertwining l h
  have le := le_iSup F
  generalize ⨆ j, F j = K at *
  let L := IntermediateField.adjoin K (b : Set ℂ)
  haveI : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let v := Module.finBasis K L
  have q' : ∀ z : L, ∀ᶠ j in Filter.atTop, ∀ i, (v.repr z i).1 ∈ F j := fun z => Filter.eventually_all.2 fun i => q _
  filter_upwards [q' 1, Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun k => q' (v i * v k),
    Filter.eventually_all.2 fun x : b => q' ⟨x, IntermediateField.subset_adjoin _ _ x.2⟩] with j h1 h2 h3 z m m'
  let A : Subalgebra (F j) ℂ :=
    { carrier := {z | ∃ y : L, y.1 = z ∧ ∀ i, (v.repr y i).1 ∈ F j}
      add_mem' := fun ⟨y, a, c⟩ ⟨y', a', c'⟩ => ⟨y + y', a ▸ a' ▸ rfl, fun i => by rw [map_add]; exact add_mem (c i) (c' i)⟩
      mul_mem' := fun ⟨y, a, c⟩ ⟨y', a', c'⟩ => ⟨y * y', a ▸ a' ▸ rfl, fun l => by
        rw [← v.sum_repr y, ← v.sum_repr y', sum_mul_sum]
        simp only [smul_mul_smul_comm, map_sum, map_smul, Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul,
          AddSubmonoidClass.coe_finset_sum]
        exact sum_mem fun i _ => sum_mem fun k _ => mul_mem (mul_mem (c i) (c' k)) (h2 i k l)⟩
      algebraMap_mem' := fun c => ⟨(⟨c, le j c.2⟩ : K) • 1, mul_one _, fun i => by rw [map_smul]; exact mul_mem c.2 (h1 i)⟩ }
  obtain ⟨y, a, c⟩ := (Subfield.closure_le (t := (A.toIntermediateField fun x h =>
    A.inv_mem_of_algebraic (x := ⟨x, h⟩) (al j x)).toSubfield)).2 (by
      rintro x (h | h)
      exacts [A.algebraMap_mem ⟨x, h⟩, ⟨_, rfl, h3 ⟨x, h⟩⟩]) m
  obtain rfl : y = (⟨z, m'⟩ : K) • 1 := Subtype.ext (a.trans (mul_one z).symm)
  obtain ⟨i, w⟩ := Finsupp.ne_iff.1 (v.repr.map_ne_zero_iff.2 (one_ne_zero (α := L)))
  have := c i
  rw [map_smul] at this
  exact mul_div_cancel_right₀ z (fun y => w (Subtype.ext y) : (v.repr 1 i).1 ≠ 0) ▸ div_mem this (h1 i)
def exists_residue_specialization {G : Type} [Group G] (k : G →* InvariantTensorStabilizer) (S : Subring ℂ) (h : ∀ g, ∀ x ∈ S, k g x ∈ S) : G →* S ≃+* S :=
  .mk' (fun g => ⟨⟨fun x => ⟨_, h g _ x.2⟩, fun x => ⟨_, h g⁻¹ _ x.2⟩, fun x => Subtype.ext (show k g⁻¹ (k g x) = x by
    rw [map_inv]; exact (k g).symm_apply_apply _), fun x => Subtype.ext (show k g (k g⁻¹ x) = x by
      rw [map_inv]; exact (k g).apply_symm_apply _)⟩,
    fun _ _ => Subtype.ext (map_mul _ _ _), fun _ _ => Subtype.ext (map_add _ _ _)⟩) fun g g' =>
    RingEquiv.ext fun x => Subtype.ext (congrArg (· x.1) (map_mul k g g'))
def dou_100 (p j : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p ^ j : ℕ))
theorem is_primitive_root_prime_pow (j : ℕ) : IsPrimitiveRoot (dou_100 p j) (p ^ j) := Complex.isPrimitiveRoot_exp _ (pp j).ne'
theorem double_pair_locus_pow_eq_one (j : ℕ) : dou_100 p (j + 1) ^ p = dou_100 p j := by
  have := exists_denominator_dual_derivation_basis (p := p)
  rw [dou_100, dou_100, ← Complex.exp_nat_mul]
  congr 1; push_cast; field_simp; ring
theorem exists_bounded_eliminant_of_invariant_family (σ : InvariantTensorStabilizer) : padic_unit_stabilizer_condition σ (cyclotomicCharacter ℂ p σ) := fun i ζ h => by
  haveI : ∀ i, NeZero ((p ^ i : ℕ) : ℂ) := fun i => ⟨Nat.cast_ne_zero.2 (pp i).ne'⟩
  exact (cyclotomicCharacter.spec p σ ζ h).trans (congrArg _ (ZMod.val_cast_of_lt (PadicInt.appr_lt _ i)))
theorem cyclotomic_eq_one_iff_fixed {σ : InvariantTensorStabilizer} {j : ℕ} : PadicInt.toZModPow j (cyclotomicCharacter ℂ p σ).1 = 1 ↔ σ (dou_100 p j) = dou_100 p j := by
  have o := exists_bounded_eliminant_of_invariant_family (p := p) 1 j _ (is_primitive_root_prime_pow j).pow_eq_one
  rw [map_one] at o
  rw [exists_bounded_eliminant_of_invariant_family σ j _ (is_primitive_root_prime_pow j).pow_eq_one, ← map_one (PadicInt.toZModPow (p := p) j)]
  exact ⟨fun h => (congrArg _ ((ZMod.val_cast_of_lt (PadicInt.appr_lt _ j)).symm.trans ((congrArg ZMod.val h).trans
    (ZMod.val_cast_of_lt (PadicInt.appr_lt _ j))))).trans o.symm, fun h => congrArg (Nat.cast : ℕ → ZMod (p ^ j))
      ((is_primitive_root_prime_pow j).pow_inj (PadicInt.appr_lt _ _) (PadicInt.appr_lt _ _) (h.trans o))⟩
variable (u e t) in
def IndependentResidueFamily : Subgroup InvariantTensorStabilizer where
  carrier := extended_automorphy_subgroup u e t
  one_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  mul_mem' := fun {a _} h h' => ⟨fun f => (congrArg a (h'.1 f)).trans (h.1 f), fun f => (congrArg a (h'.2 f)).trans (h.2 f)⟩
  inv_mem' := fun {a} h => ⟨fun f => a.symm_apply_eq.2 (h.1 f).symm, fun f => a.symm_apply_eq.2 (h.2 f).symm⟩
variable (u e t) in
def complex_of_rooted_direction_system : IndependentResidueFamily u e t →* ℤ_[p]ˣ := (cyclotomicCharacter ℂ p).comp (IndependentResidueFamily u e t).subtype
theorem map_eq_zero_iff_valuation_lt_one {g : IndependentResidueFamily u e t} : g ∈ (complex_of_rooted_direction_system u e t).ker ↔ ∀ j, g.1 (dou_100 p j) = dou_100 p j :=
  (Units.ext_iff.trans PadicInt.ext_of_toZModPow.symm).trans (forall_congr' fun j => by rw [← cyclotomic_eq_one_iff_fixed, Units.val_one, map_one]; rfl)
abbrev automorphic_forms_1 (e : PowerSeries u.W →+* ℂ) (t : ℕ → ℂ) (j : ℕ) : Subfield ℂ := Subfield.closure (e.range ∪ {t j, dou_100 p j} : Set ℂ)
theorem automorphic_forms_monotone (h : ArithmeticProjectorData u e t) : Monotone (automorphic_forms_1 e t) := monotone_nat_of_le_succ fun j => Subfield.closure_le.2 (by
  rintro _ (v | rfl | rfl)
  exacts [Subfield.subset_closure (.inl v), h.2 j ▸ pow_mem (Subfield.subset_closure (.inr (.inl rfl))) _,
    double_pair_locus_pow_eq_one (p := p) j ▸ pow_mem (Subfield.subset_closure (.inr (.inr rfl))) _])
theorem fixes_generated_subfield {j : ℕ} {b : Finset ℂ} {g : IndependentResidueFamily u e t} (h : g.1 (dou_100 p j) = dou_100 p j) (h' : ∀ a ∈ b, g.1 a = a) {x : ℂ}
    (m : x ∈ Subfield.closure (automorphic_forms_1 e t j ∪ b : Set ℂ)) : g.1 x = x :=
  (Subfield.closure_le (t := g.1.toRingHom.eqLocusField (RingHom.id ℂ))).2 (Set.union_subset (Subfield.closure_le.2 (by
    rintro _ (⟨f, rfl⟩ | rfl | rfl)
    exacts [g.2.1 f, g.2.2 j, h])) h') m
theorem eventually_mem_subfield_closure (a : PowerSeriesIntegralModel u e O) (h : ArithmeticProjectorData u e t) (b : Finset ℂ) {x : ℂ} (f : ∀ g ∈ (complex_of_rooted_direction_system u e t).ker, (∀ a ∈ b, g.1 a = a) → g.1 x = x) :
    ∀ᶠ j in Filter.atTop, x ∈ Subfield.closure (automorphic_forms_1 e t j ∪ b : Set ℂ) := by
  have local_congruence_of_intertwining : Monotone fun j => Subfield.closure (automorphic_forms_1 e t j ∪ b : Set ℂ) := fun _ _ l =>
    Subfield.closure_mono (Set.union_subset_union_left _ (automorphic_forms_monotone h l))
  obtain ⟨_, q⟩ := nor_100 a _ local_congruence_of_intertwining fun f => Subfield.subset_closure (.inl (Subfield.subset_closure (.inl ⟨f, rfl⟩)))
  generalize (⨆ j, Subfield.closure (automorphic_forms_1 e t j ∪ b : Set ℂ)) = F at *
  obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) x).2 fun σ =>
    have k : ∀ j, ∀ z ∈ (e.range ∪ {t j, dou_100 p j} : Set ℂ), σ z = z := fun j z m =>
      σ.commutes ⟨z, (q _).2 ⟨j, Subfield.subset_closure (.inl (Subfield.subset_closure m))⟩⟩
    f ⟨σ.toRingEquiv, fun f => k 0 _ (.inl ⟨f, rfl⟩), fun j => k j _ (.inr (.inl rfl))⟩ (map_eq_zero_iff_valuation_lt_one.2 fun j => k j _ (.inr (.inr rfl)))
      fun z m => σ.commutes ⟨z, (q _).2 ⟨0, Subfield.subset_closure (.inr m)⟩⟩
  exact ((q _).1 y.2).elim fun i m => (Filter.eventually_ge_atTop i).mono fun j l => local_congruence_of_intertwining l m
theorem valuation_le_one_of_integral_model (a : PowerSeriesIntegralModel u e O) {u₀ : bounded_lattice_pairs_of_mem p} (s₀ : O →+* ℂ) (h : ∀ x : O, x.1 ∈ e.range → s₀ x ∈ u₀.W) (x : O) : u₀.v.ν (s₀ x) ≤ 1 := by
  have l : e.range ≤ O := fun y m => (a.int _).2 (isIntegral_algebraMap (x := (⟨y, m⟩ : e.range)))
  obtain ⟨f, m, z⟩ := (a.int _).1 x.2
  exact mem_of_integral_elem (s₀.comp (Subring.inclusion l)) (fun r => ((u₀.hW _).1 (h _ r.2)).2) ⟨f, m, by
    rw [← Polynomial.hom_eval₂, show Polynomial.eval₂ _ x f = 0 from Subtype.ext ((Polynomial.hom_eval₂ f _ O.subtype x).trans z),
      map_zero]⟩
theorem valuation_map_le_one_of_mem (a : PowerSeriesIntegralModel u e O) (g : valuation_comparison_at_level u e u' s) {x : ℂ} (m : x ∈ O) : u'.v.ν (s x) ≤ 1 :=
  valuation_le_one_of_integral_model a (s.comp O.subtype) (fun _ ⟨f, y⟩ => (congrArg s y ▸ (g f).1 :)) ⟨x, m⟩

open Classical in
theorem is_transcendence_basis_sum_elim (weighted_product_pos_and_bound : padic_root_of_unity_specialization) (fr : continuous_measure_condition) (sp : integer_polynomial_root_and_separation_bounds) (h2 : 2 < p) (a : PowerSeriesIntegralModel u e O) (h : ArithmeticProjectorData u e t) (g1 : valuation_comparison_at_level u e u' s) (g2 : ∀ j, s (t j) ∈ u'.K)
    (N : Subgroup (IndependentResidueFamily u e t)) [N.Normal] [N.FiniteIndex] (b : Finset ℂ) (evr_100 : ∀ σ ∈ extended_automorphy_subgroup u e t, ∀ x ∈ b, σ x ∈ b)
    (exi_122 : ∀ x ∈ b, x ∈ O) (blm_100 : ∀ g ∈ N, ∀ x ∈ b, g.1 x = x) (def_100 : ∀ g ∈ (complex_of_rooted_direction_system u e t).ker, g ∉ N → ∃ (m k : ℕ) (x y : Fin k → ℂ),
      (∀ i, x i ∈ b ∧ y i ∈ b) ∧ ∑ i, x i * (g.1 (y i) - y i) = (p : ℂ) ^ m) :
    ∃ (j n : ℕ) (x y : Fin (n + 1) → ℂ), (∀ w, (∃ i, w = x i ∨ w = y i) → w ∈ NumberFieldGenerationBounds p O ∧ w ∈ Subfield.closure (automorphic_forms_1 e t j ∪ b : Set ℂ) ∧
      ∀ g ∈ (complex_of_rooted_direction_system u e t).ker, u'.v.ν (s (g.1 w)) ≤ p) ∧ (∀ g ∈ (complex_of_rooted_direction_system u e t).ker, ∑ i, x i * g.1 (y i) = if g ∈ N then 1 else 0) ∧
      ∑ᶠ c : (complex_of_rooted_direction_system u e t).ker ⧸ N.subgroupOf (complex_of_rooted_direction_system u e t).ker, c.out.1.1 (y 0) = 1 := by
  have bracket_quadratic_form_le : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  generalize hH : (complex_of_rooted_direction_system u e t).ker = H at def_100 ⊢
  have kf : ∀ g : H, ∀ j, g.1.1 (dou_100 p j) = dou_100 p j := fun g => map_eq_zero_iff_valuation_lt_one.1 (hH ▸ g.2)
  letI := Fintype.ofFinite (H ⧸ N.subgroupOf H)
  have on : ∀ c : H ⧸ N.subgroupOf H, c ≠ 1 → c.out.1 ∉ N := fun c z m => z (c.out_eq'.symm.trans ((QuotientGroup.eq_one_iff _).2 m))
  obtain ⟨r, tendsto_inv_pow_at_top_zero, r1, r2⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (p : ℝ)⁻¹ ≤ r ^ #({1}ᶜ : Finset (H ⧸ N.subgroupOf H)) := by
    obtain ⟨r, l, m⟩ := ((((continuous_pow #({1}ᶜ : Finset (H ⧸ N.subgroupOf H))).tendsto' (1 : ℝ) 1 (one_pow _)).eventually_const_le
      (inv_lt_one_of_one_lt₀ bracket_quadratic_form_le)).and (lt_mem_nhds one_pos)).exists_lt
    exact ⟨r, m.2, l, m.1⟩
  choose! z z0 map_zeta_ratio_inv_action determinant_product_equations_of_fintype using fun (c : H ⧸ N.subgroupOf H) (w : c ≠ 1) => sp p u e t O h2 a h u' s b r g1 g2 r1 evr_100 _ c.out.1.2
    (MonoidHom.mem_ker.1 (hH ▸ c.out.2 : c.out.1 ∈ (complex_of_rooted_direction_system u e t).ker) ▸ exists_bounded_eliminant_of_invariant_family (p := p) c.out.1.1) (by
      obtain ⟨m, k, x, y, v, q⟩ := def_100 _ c.out.2 (on c w)
      by_contra! f
      exact pow_ne_zero m exists_denominator_dual_derivation_basis (q.symm.trans (sum_eq_zero fun i _ => by rw [f _ (v i).2, sub_self, mul_zero])))
  obtain ⟨_, -⟩ := nor_100 a _ (automorphic_forms_monotone h) fun f => Subfield.subset_closure (.inl ⟨f, rfl⟩)
  obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := ((algebraic_dependence_over_tower _ (automorphic_forms_monotone h) (fun j x => J.equivariant_orbit_linear_map (RingHom.id ℂ) (fun _ m => Subfield.subset_closure (.inl m)) (a.alg x))
    b).and (Filter.eventually_all.2 fun c : {c : H ⧸ N.subgroupOf H // c ≠ 1} => eventually_mem_subfield_closure a h b (x := z c) fun g v w =>
      map_zeta_ratio_inv_action c c.2 _ g.2 (MonoidHom.mem_ker.1 v ▸ exists_bounded_eliminant_of_invariant_family (p := p) g.1) w)).exists
  obtain ⟨O', _, _, _, e', i', r'⟩ := weighted_product_pos_and_bound p u e t O h2 a h j _ (is_primitive_root_prime_pow j).pow_eq_one
  have le : e.range ≤ e'.range := fun x v => r'.ge (Subring.subset_closure (.inl v))
  obtain ⟨n, x, x0, li, exists_unit_intertwiner_2⟩ := (fr O' e' b i' fun x v => (is_integral_mono le ((a.int _).1 (exi_122 x v))).isAlgebraic).2
  have transformed_chart_value : e'.range ≤ O := r'.trans_le (root_of_unity_subring_le a h j (is_primitive_root_prime_pow j).pow_eq_one)
  have cusp_norm_bounds : ∀ y ∈ e'.range, y ∈ Subfield.closure (automorphic_forms_1 e t j ∪ b : Set ℂ) ∧ ∀ g : H, g.1.1 y = y := fun y v =>
    have w := Subfield.subring_closure_le _ (r'.le v)
    ⟨Subfield.subset_closure (.inl w), fun g => fixes_generated_subfield (b := ∅) (kf g j) nofun (Subfield.subset_closure (.inl w))⟩
  let S := O ⊓ (Subfield.closure (automorphic_forms_1 e t j ∪ b : Set ℂ)).toSubring
  replace exists_unit_intertwiner_2 : ∀ y, y ∈ Submodule.span e'.range (Set.range x) ↔ y ∈ S := fun y => (exists_unit_intertwiner_2 y).trans
    ⟨fun v => ⟨mem_of_is_integral a (is_integral_mono transformed_chart_value v.2), Subfield.closure_le.2 (Set.union_subset (fun y v => (cusp_norm_bounds y v).1) fun _ v =>
      Subfield.subset_closure (.inr v)) v.1⟩, fun v => ⟨Subfield.closure_le.2 (Set.union_subset (Subfield.closure_le.2 fun y v =>
        Subfield.subset_closure (.inl (r'.ge (Subring.subset_closure v)))) fun _ v => Subfield.subset_closure (.inr v)) v.2,
      is_integral_mono le ((a.int _).1 v.1)⟩⟩
  let α : H ⧸ N.subgroupOf H →* S ≃+* S := QuotientGroup.lift _ (exists_residue_specialization ((IndependentResidueFamily u e t).subtype.comp H.subtype) S fun g y v =>
    ⟨stabilizer_maps_order_into_self a g.1.2.1 v.1, (Subfield.closure_le (t := Subfield.comap g.1.1.toRingHom
      (Subfield.closure (automorphic_forms_1 e t j ∪ b : Set ℂ)))).2 (Set.union_subset (fun y w =>
      (congrArg (· ∈ Subfield.closure (automorphic_forms_1 e t j ∪ b : Set ℂ)) (fixes_generated_subfield (b := ∅) (kf g j) nofun (Subfield.subset_closure (.inl w)))).mpr (Subfield.subset_closure (.inl w)))
      fun y w => Subfield.subset_closure (.inr (evr_100 _ g.1.2 y w))) v.2⟩) fun g v =>
    RingEquiv.ext fun y => Subtype.ext (fixes_generated_subfield (kf g j) (blm_100 _ v) y.2.2)
  have h_loc_8021 : ∀ (g : H) y, (α g y).1 = g.1.1 y := fun _ _ => rfl
  have h_loc_8104 : ∀ c y, (α c y).1 = c.out.1.1 y := fun c y => by rw [← h_loc_8021, QuotientGroup.out_eq']
  have bs : ∀ y ∈ b, y ∈ S := fun y v => ⟨exi_122 y v, Subfield.subset_closure (.inr v)⟩
  choose! m k indexed_univariate_polynomial analytic_jet_coordinates v1 v2 using fun (c : H ⧸ N.subgroupOf H) (w : c ≠ 1) => def_100 _ c.out.2 (on c w)
  have : ∀ c, c ≠ 1 → ∃ d ∈ Ideal.span (Set.range fun y => α c y - y), r < u'.v.ν (s d.1) := fun c w =>
    ⟨_, Ideal.subset_span ⟨⟨z c, z0 c w, deriv_eq_sub_base_value ⟨c, w⟩⟩, rfl⟩, (determinant_product_equations_of_fintype c w).trans_eq (congrArg (fun y => u'.v.ν (s (y - _))) (h_loc_8104 c ⟨z c, z0 c w, deriv_eq_sub_base_value ⟨c, w⟩⟩).symm)⟩
  choose! d d1 d2 using this
  obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := exists_dual_coordinate_expansion α (fun i => ⟨x i, (exists_unit_intertwiner_2 _).1 (Submodule.subset_span ⟨i, rfl⟩)⟩) (Subtype.ext x0) (fun c f q i =>
    Subtype.ext (congrArg (fun z : e'.range => z.1) (Fintype.linearIndependent_iff.1 li (fun i => ⟨c i, r'.ge (exists_invertible_matrix_of_composition weighted_product_pos_and_bound fr h2 a h j
      (is_primitive_root_prime_pow j).pow_eq_one (c i).2.1 (derivation_coordinate_eq_sum _ (c i).2.2 ((eventually_mem_subfield_closure a h ∅ fun g v _ => congrArg Subtype.val
        (f i (⟨g, hH ▸ v⟩ : H))).exists.elim fun l w => le_iSup (automorphic_forms_1 e t) l (by simpa using w))))⟩)
      ((sum_congr rfl fun i _ => mul_comm _ _).trans ((map_sum S.subtype _ _).symm.trans (congrArg Subtype.val q))) i))) (fun y => by
    obtain ⟨c, q⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((exists_unit_intertwiner_2 y).2 y.2)
    exact ⟨fun i => ⟨c i, transformed_chart_value (c i).2, (cusp_norm_bounds _ (c i).2).1⟩, fun i g => Subtype.ext ((h_loc_8104 g _).trans ((cusp_norm_bounds _ (c i).2).2 _)),
      Subtype.ext ((map_sum S.subtype _ _).trans ((sum_congr rfl fun i _ => mul_comm _ _).trans q)).symm⟩) (fun c => p ^ m c) d (fun c w => ⟨by
    rw [show (p : S) ^ m c = ∑ i, ⟨_, bs _ (v1 c w i).1⟩ * (α c ⟨_, bs _ (v1 c w i).2⟩ - ⟨_, bs _ (v1 c w i).2⟩) from
      Subtype.ext (by simp [h_loc_8104, v2 c w])]
    exact sum_mem fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩), d1 c w⟩) fun c g => by simp
  rw [prod_pow_eq_pow_sum] at mixed_anticommutator_eq_scaled_delta y2 h_le_4472
  generalize ∑ c ∈ {1}ᶜ, m c = M at mixed_anticommutator_eq_scaled_delta y2 h_le_4472
  have pm := pow_ne_zero M (exists_denominator_dual_derivation_basis (p := p))
  refine ⟨j, n, x, fun i => (Y i).1 / p ^ M, ?_, fun g v => ?_, ?_⟩
  · rintro _ ⟨i, rfl | rfl⟩
    · have := (exists_unit_intertwiner_2 _).1 (Submodule.subset_span ⟨i, rfl⟩)
      exact ⟨subring_le_generation_bound this.1, this.2, fun g _ => (valuation_map_le_one_of_mem a g1 (stabilizer_maps_order_into_self a g.2.1 this.1)).trans bracket_quadratic_form_le.le⟩
    refine ⟨⟨M, (mul_div_cancel₀ _ pm).symm ▸ (Y i).2.1⟩, div_mem (Y i).2.2 (pow_mem (natCast_mem _ p) M), fun g v => ?_⟩
    obtain ⟨Z, q⟩ := h_le_4472 (⟨g, v⟩ : H) i
    have l := valuation_map_le_one_of_mem a g1 Z.2.1
    rw [show Z.1 = (∏ c ∈ {1}ᶜ, (d c).1) * g.1 ((Y i).1 / p ^ M) by
      rw [map_div₀, map_pow, map_natCast, ← mul_div_assoc, eq_div_iff pm, mul_comm]
      simpa [h_loc_8021] using congrArg Subtype.val q.symm, map_mul, map_mul, map_prod, map_prod] at l
    rw [← inv_mul_le_one₀ (one_pos.trans bracket_quadratic_form_le)]
    refine (mul_le_mul_of_nonneg_right (r2.trans ?_) (u'.v.ν.nonneg _)).trans l
    rw [← prod_const]
    gcongr with c w
    exact (d2 c (by simpa using w)).le
  · have := congrArg Subtype.val (mixed_anticommutator_eq_scaled_delta (⟨g, v⟩ : H))
    simp only [map_div₀, map_pow, map_natCast, ← mul_div_assoc, ← sum_div, div_eq_iff pm]
    simpa [h_loc_8021, apply_ite Subtype.val, Subgroup.mem_subgroupOf] using this
  · simp only [finsum_eq_sum_of_fintype, map_div₀, map_pow, map_natCast, ← sum_div, div_eq_iff pm]
    simpa [h_loc_8104] using congrArg Subtype.val y2

end finite_scale_index.PadicIntertwinerCompatibility.valuation_subring_predicate_condition
