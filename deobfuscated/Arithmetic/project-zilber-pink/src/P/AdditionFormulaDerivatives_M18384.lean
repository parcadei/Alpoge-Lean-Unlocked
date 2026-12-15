import P.DifferentialGeneratingSystem_M22254

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.InvariantOrthogonalityConditions
open NumberField IsDedekindDomain HeightOneSpectrum WithZero Module
open scoped Classical
variable {L : Type} [Field L] [NumberField L] {S T : Set (PadicComplexValuation L)} {l k : ℕ} {ζ : L} {v : PadicComplexValuation L} {a x : ConvexEquivariantParametrization L} {H : AddSubgroup (Isr_100 L)}

def uniform_polynomial_criterion (S : Set (PadicComplexValuation L)) : AddSubgroup (Isr_100 L) := ⨅ v ∈ S, (Finsupp.applyAddHom v).ker
theorem uniform_criterion_iff_congruent {d : Isr_100 L} : d ∈ uniform_polynomial_criterion S ↔ ∀ v ∈ S, d v = 0 := by simp only [uniform_polynomial_criterion, AddSubgroup.mem_iInf]; rfl
def derivation_place_bound_1 (S : Set (PadicComplexValuation L)) (k e : ℕ) (d : Isr_100 L) : Prop := ∃ z ∈ V S k, ∃ c ∈ uniform_polynomial_criterion S, d = exists_monic_division_degree_bound z + e • c
theorem map_sub_sum_zsmul {d d' : Isr_100 L} (m : d' ∈ H) (h : ∀ v, d v ≠ d' v → .single v 1 ∈ H) : d ∈ H :=
  sub_add_cancel d d' ▸ add_mem (gen fun v q => h v (sub_ne_zero.1 q)) m
theorem mem_sup_multiples_iff : x ∈ V S k ⊔ EtaleChartExtension l ↔ ∃ c, x - l • c ∈ V S k := AddSubgroup.mem_sup.trans
  ⟨fun ⟨_, p, _, ⟨c, q⟩, e⟩ => ⟨c, mem_add_subgroup_of_eq (sub_eq_of_eq_add (e.symm.trans (congrArg _ q.symm))) p⟩,
    fun ⟨c, p⟩ => ⟨_, p, _, ⟨c, rfl⟩, sub_add_cancel _ _⟩⟩
theorem exists_graded_valuation_bounds (h : eigenvalue_valuation_eq_of_integral_left_mul v l = 1) : GermExpressionBound l a v ↔ a ∈ V {v} 0 ⊔ EtaleChartExtension l := by
  rw [mem_sup_multiples_iff, GermExpressionBound, h, one_pow]; exact exists_congr fun _ => ⟨fun q _ e => e ▸ q, fun q => q v rfl⟩
theorem exists_residue_multiple_sub_mem (p : l.Prime) (m : a ∈ U {v}) (n : a ∉ V {v} 0 ⊔ EtaleChartExtension l) (q : x ∈ U {v}) : ∃ j : Fin l, x - j.1 • a ∈ V {v} 0 ⊔ EtaleChartExtension l := by
  have := Fact.mk p
  obtain ⟨g, -, h, -⟩ := exists_residue_unit_generator v
  obtain ⟨i, e⟩ := h a m
  obtain ⟨s, f⟩ := h x q
  have z : (i : ZMod l) ≠ 0 := fun z => by
    obtain ⟨t, rfl⟩ := (ZMod.natCast_eq_zero_iff i l).1 z
    exact n (mem_sup_multiples_iff.2 ⟨t • g, mul_smul l t g ▸ e⟩)
  obtain ⟨t, r⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (s - ((s : ZMod l) / i).val * i) l).1 (by simp [z])
  refine ⟨⟨_, ((s : ZMod l) / i).val_lt⟩, mem_sup_multiples_iff.2 ⟨t • g, mem_add_subgroup_of_eq ?_ (sub_mem f (nsmul_mem e ((s : ZMod l) / i).val))⟩⟩
  linear_combination (norm := module) r • g
theorem global_mem_of_local_mem (f : T.Finite) (h : ∀ t ∈ T, eigenvalue_valuation_eq_of_integral_left_mul t l = 1) (m : ∀ t ∈ T, x ∈ V {t} 0 ⊔ EtaleChartExtension l) (k : ℕ) : x ∈ V T k ⊔ EtaleChartExtension l := by
  choose! c e using fun t q => mem_sup_multiples_iff.1 (m t q)
  obtain ⟨y, q⟩ := exists_simultaneous_approximation f c 0
  obtain ⟨z, r⟩ := smo_100 h (show x - l • y ∈ V T 0 from fun t i => mem_add_subgroup_of_eq (H := V {t} 0) (a := x - l • y) (by module)
    (sub_mem (e t i) (nsmul_mem (q t i) l)) t rfl) k
  exact mem_sup_multiples_iff.2 ⟨y + z, by rwa [smul_add, ← sub_sub]⟩
theorem relative_index_eq_nsmul_index (z : l ≠ 0) : (EtaleChartExtension l).relIndex (U S) = block_mem_lie_algebra_iff (U S) (nsmulAddMonoidHom l) := by
  rw [← AddSubgroup.inf_relIndex_right]
  refine congrArg (AddSubgroup.relIndex · _) (le_antisymm ?_ (by rintro _ ⟨x, q, rfl⟩; exact ⟨⟨x, rfl⟩, nsmul_mem q l⟩))
  rintro _ ⟨⟨x, rfl⟩, q⟩
  exact ⟨x, fun v m => (smul_eq_zero.1 ((map_nsmul _ _ _).symm.trans (q v m))).resolve_left z, rfl⟩
theorem low (p : l.Prime) (z : IsPrimitiveRoot ζ l) (f : S.Finite) :
    l ^ (Nat.card S + finrank ℤ (U (F := L) .univ) + 1) ≤ (EtaleChartExtension l).relIndex (U Sᶜ) := by
  obtain ⟨_, e, -⟩ := s_units_finite_and_rank f
  obtain ⟨a, b⟩ := exi_111 (H := U Sᶜ) p.ne_zero
  rw [relative_index_eq_nsmul_index p.ne_zero, a, e, pow_succ]
  refine Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.pos_of_ne_zero b) ?_)
  rw [transfer_of_algebraic_independent_images, AddSubgroup.relIndex_bot_left]
  exact (dvd_of_eq ((IsPrimitiveRoot.coe_units_iff (ζ := Units.mk0 ζ (z.ne_zero p.ne_zero))).1 z).eq_orderOf).trans (AddSubgroup.addOrderOf_dvd_natCard _
    (x := mk ζ (z.ne_zero p.ne_zero)) ⟨fun v _ => exists_finite_span_of_integral_generators.2 (valuation_eq_one_of_pow_eq_one_1 _ p.ne_zero ((congrArg _ z.1).trans (map_one _))),
      equivariant_parametrization_injective ((character_nsmul _ _).trans z.1)⟩)
theorem closed_of_valuation_comparison (p : l.Prime) (z : IsPrimitiveRoot ζ l) (f : S.Finite) (h : ∀ v ∈ S, exp (-(k : ℤ)) ≤ eigenvalue_valuation_eq_of_integral_left_mul v l ^ l) :
    (V S k ⊔ EtaleChartExtension l).index ≠ 0 ∧ (V S k ⊔ EtaleChartExtension l).index ≤ l ^ (2 * Nat.card S + finrank ℚ L) := by
  have := f.to_subtype
  obtain ⟨_, e, s⟩ := s_units_finite_and_rank f
  let π := QuotientAddGroup.mk' (V S k)
  have exists_integral_regular_representation : π.ker = V S k := QuotientAddGroup.ker_mk' _
  have t := AddSubgroup.map_top_of_surjective π (QuotientAddGroup.mk'_surjective _)
  obtain ⟨_, f2⟩ := induced_homology_map (H := U Sᶜ) π
  obtain ⟨_, map_ring_bifiltration_exp_mul_exp⟩ := finite_and_rank_of_finite_index (le_top (a := (U Sᶜ).map π)) (by
    rw [← t, AddSubgroup.relIndex_map_map, top_sup_eq, AddSubgroup.relIndex_top_right, exists_integral_regular_representation]; exact (s k).1)
  obtain ⟨a, b⟩ := exi_111 (H := (⊤ : AddSubgroup (ConvexEquivariantParametrization L ⧸ V S k))) p.ne_zero
  rw [exists_integral_regular_representation, (s k).2, e, map_ring_bifiltration_exp_mul_exp, add_left_inj] at f2
  rw [block_mem_lie_algebra_iff, show AddSubgroup.map (nsmulAddMonoidHom l) ⊤ = (EtaleChartExtension l).map π from le_antisymm (by rintro _ ⟨⟨x⟩, -, rfl⟩; exact ⟨_, ⟨x, rfl⟩, rfl⟩)
    (by rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨π x, trivial, rfl⟩), AddSubgroup.relIndex_top_right, AddSubgroup.index_map, exists_integral_regular_representation,
    AddMonoidHom.range_eq_map, t, AddSubgroup.index_top, mul_one, sup_comm, f2] at a
  have analytic_at_of_local_condition : (l : L) ≠ 0 := Nat.cast_ne_zero.2 p.ne_zero
  have := Ideal.finiteQuotientOfFreeOfNeBot (Ideal.span {(l : 𝓞 L)}) (mt Ideal.span_singleton_eq_bot.1 (Nat.cast_ne_zero.2 p.ne_zero))
  obtain ⟨ρ, o⟩ := exists_prescribed_valuations f (fun _ => k + 1) 0
  have m : ∀ q : ↥(⊤ ⊓ (nsmulAddMonoidHom (α := ConvexEquivariantParametrization L ⧸ V S k) l).ker), l • q.1.out ∈ V S k := fun q =>
    exists_integral_regular_representation.le ((map_nsmul π l _).trans ((congrArg (l • ·) (QuotientAddGroup.out_eq' q.1)).trans q.2.2))
  choose! i ist_101 _ ite_101 using fun q v (j : v ∈ S) => definable_coordinate_bounds (eigenvalue_valuation_eq_of_integral_left_mul v) z p.pos ((congrArg (eigenvalue_valuation_eq_of_integral_left_mul v <| · - 1) (character_nsmul _ l)).ge.trans_lt ((m q v j).trans_le (h v j)))
  choose c hc using fun q : ↥(⊤ ⊓ (nsmulAddMonoidHom (α := ConvexEquivariantParametrization L ⧸ V S k) l).ker) => cont_diff_at_complex_linear_apply f (t := fun v => l * (u q.1.out - ζ ^ i q v) / u ρ) (fun v j => by
    rw [map_div₀, map_mul, ite_101 q v j, ← character_nsmul, valuation_exponent_eq_of_agree.1 (o v j).1, div_le_one₀ exp_pos, ← lt_mul_exp_iff_le exp_ne_zero, ← exp_add,
      neg_add, neg_add_cancel_right]
    exact m q v j) fun v => valuation_eigenvalue_ne_zero (v := v) analytic_at_of_local_condition
  refine ⟨a.trans_ne (mul_ne_zero (pow_ne_zero _ p.ne_zero) b), a.trans_le ?_⟩
  rw [two_mul, add_assoc, pow_add]
  refine Nat.mul_le_mul_left _ ((exists_common_coordinate_indexing (fun q => (fun v : S => (⟨i q v, ist_101 q v v.2⟩ : Fin l), Ideal.Quotient.mk (Ideal.span {(l : 𝓞 L)}) (c q)))
    fun q r j => ?_).2.trans_eq (by
      rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, pow_add, ← RingOfIntegers.rank, ← Ideal.absNorm_span_natCast]; rfl))
  rw [← QuotientAddGroup.out_eq' q.1, ← QuotientAddGroup.out_eq' r.1]
  refine exists_integral_regular_representation.ge (sub_mem_iff_valuation_lt.2 fun v n => ?_)
  obtain ⟨d, deriv_eq_sub_base_value⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (congrArg Prod.snd j))
  have derivation_coordinate_eq_sum : i q v = i r v := congrArg Fin.val (congrFun (congrArg Prod.fst j) ⟨v, n⟩)
  have := Valuation.map_add_le _ (Valuation.map_sub_lt _ (hc r v n) (hc q v n)).le (show eigenvalue_valuation_eq_of_integral_left_mul v (eventually_eq_of_equal_invariants (c q - c r)) ≤ eigenvalue_valuation_eq_of_integral_left_mul v l by
    rw [deriv_eq_sub_base_value, map_mul, map_mul, map_natCast]; exact mul_le_of_le_one_right' (poly_prime_of_valuation_test d))
  rw [derivation_coordinate_eq_sum, map_sub, show ∀ a b x y w : L, a - l * (y - w) / u ρ - (b - l * (x - w) / u ρ) + (b - a) = l * ((x - y) / u ρ) from
    fun _ _ _ _ _ => by ring, map_mul, mul_le_iff_le_one_right (zero_lt_iff.2 (valuation_eigenvalue_ne_zero analytic_at_of_local_condition)), map_div₀, valuation_exponent_eq_of_agree.1 (o v n).1,
    div_le_one₀ exp_pos] at this
  rw [valuation_eq_one_of_pow_eq_one_1 (eigenvalue_valuation_eq_of_integral_left_mul v) p.ne_zero ((congrArg (eigenvalue_valuation_eq_of_integral_left_mul v) (character_nsmul _ l)).symm.trans (exists_finite_span_of_integral_generators.1 (graded_piece_le (m r) v n))), mul_one]
  exact this.trans_lt (exp_lt_exp.2 (by omega))

theorem addition_formula_derivatives [IsTotallyComplex L] (p : l.Prime) (z : IsPrimitiveRoot ζ l) (f : S.Finite) (h : ∀ v ∉ S, eigenvalue_valuation_eq_of_integral_left_mul v l = 1)
    (π : PadicComplexValuation L → ConvexEquivariantParametrization L) (pd : ∀ P, ∀ v ∉ S, valuation_pow_degree_le_of_total_degree_le v (π P) = Finsupp.single P 1 v) (k₀ : ℕ) : ∃ A : Set (ConvexEquivariantParametrization L), A.Finite ∧ A ⊆ U Sᶜ ∧
      ∀ P ∉ S, (∀ a ∈ A, a ∈ V {P} 0 ⊔ EtaleChartExtension l) → derivation_place_bound_1 S k₀ l (.single P 1) := by
  have r : ∀ a ∈ U Sᶜ, ∀ v ∉ S, GermExpressionBound l a v ∨ eigenvalue_valuation_eq_of_integral_left_mul v l = 1 ∧ valuation_pow_degree_le_of_total_degree_le v a = 0 := fun a m v n => .inr ⟨h v n, m v n⟩
  have lo := low p z f
  obtain ⟨T, ⟨t1, t2⟩, matrix_submodule_bound_combined⟩ := (wellFounded_lt (α := Finset (PadicComplexValuation L))).has_min
    {T | (∀ t ∈ T, t ∉ S) ∧ ∀ a ∈ U Sᶜ, (∀ t ∈ T, a ∈ V {t} 0 ⊔ EtaleChartExtension l) → a ∈ EtaleChartExtension l} (by
    have := AddSubgroup.index_ne_zero_iff_finite.1 ((pow_pos p.pos _).trans_le lo).ne'
    choose t a b using fun q : {q : U Sᶜ ⧸ (EtaleChartExtension l).addSubgroupOf (U Sᶜ) // q.out.1 ∉ EtaleChartExtension l} =>
      show ∃ t ∉ S, q.1.out.1 ∉ V {t} 0 ⊔ EtaleChartExtension l from by_contra fun n => by
        obtain ⟨_, H, -, -, c, v, e⟩ := exists_subgroup_of_primitive_root p z q.2 f (r _ q.1.out.2)
        exact e (c v (or_iff_not_imp_left.2 fun m => (exists_graded_valuation_bounds (h v m)).2 (by_contra fun j => n ⟨v, m, j⟩)))
    refine ⟨(Set.finite_range t).toFinset, fun _ q => ((Set.finite_range t).mem_toFinset.1 q).elim fun i e => e ▸ a i, fun x m n => by_contra fun j => ?_⟩
    obtain ⟨y, e⟩ := QuotientAddGroup.mk_out_eq_mul ((EtaleChartExtension l).addSubgroupOf (U Sᶜ)) ⟨x, m⟩
    refine b ⟨QuotientAddGroup.mk ⟨x, m⟩, fun i => j ((add_mem_cancel_right (show y.1.1 ∈ EtaleChartExtension l from y.2)).1
      (mem_add_subgroup_of_eq (a := x + y.1.1) (congrArg Subtype.val e).symm i))⟩ ?_
    exact mem_add_subgroup_of_eq (b := x + y.1.1) (congrArg Subtype.val e) (add_mem (n _ ((Set.finite_range t).mem_toFinset.2 ⟨_, rfl⟩)) (AddSubgroup.mem_sup_right (show y.1.1 ∈ EtaleChartExtension l from y.2))))
  choose! a a1 a2 a3 using fun t (m : t ∈ T) => show ∃ a ∈ U Sᶜ, (∀ s ∈ T, s ≠ t → a ∈ V {s} 0 ⊔ EtaleChartExtension l) ∧ a ∉ V {t} 0 ⊔ EtaleChartExtension l from
    by_contra fun n => matrix_submodule_bound_combined (T.erase t) ⟨fun s q => t1 s (Finset.mem_of_mem_erase q), fun x q j => t2 x q fun s i => by_contra fun c =>
      n ⟨x, q, fun s i e => j s (Finset.mem_erase.2 ⟨e, i⟩), (by_contra fun e => c (j s (Finset.mem_erase.2 ⟨e, i⟩)) : s = t) ▸ c⟩⟩
      (Finset.erase_ssubset m)
  have c2 := fun (t : T) x (q : valuation_pow_degree_le_of_total_degree_le t.1 x = 0) => exists_residue_multiple_sub_mem p (fun _ e => e ▸ a1 t t.2 _ (t1 t t.2)) (a3 t t.2) (x := x) fun _ e => e ▸ q
  choose! k H h1 h2 h3 h4 using fun t (m : t ∈ T) => exists_subgroup_of_primitive_root p z (fun q => a3 t m (AddSubgroup.mem_sup_right q)) f (r _ (a1 t m))
  obtain ⟨k₁, d1⟩ := exists_polynomial_relation_of_finrank_lt f fun v => pow_ne_zero l (valuation_eigenvalue_ne_zero (v := v) (Nat.cast_ne_zero.2 p.ne_zero))
  obtain ⟨n, n0, n1, power_growth_estimate_of_le_pow⟩ : ∃ n, k₀ ≤ n ∧ k₁ ≤ n ∧ ∀ t ∈ T, k t ≤ n := ⟨k₀ + k₁ + T.sup k, by omega, by omega, fun t m =>
    (Finset.le_sup m).trans (Nat.le_add_left _ _)⟩
  replace d1 := fun v m => le_trans (exp_le_exp.2 (show -(n : ℤ) ≤ -k₁ by omega)) (d1 v m)
  have A : (V S n ⊔ EtaleChartExtension l) ⊓ U (S ∪ T)ᶜ ≤ EtaleChartExtension l := fun b m => by_contra fun j => by
    have s : ∀ v ∈ S, GermExpressionBound l b v := fun v q => (mem_sup_multiples_iff.1 m.1).imp fun c e => (e v q).trans_le (d1 v q)
    obtain ⟨i, G, g1, -, g2, v, e⟩ := exists_subgroup_of_primitive_root p z j T.finite_toSet fun v q => (em (v ∈ S)).imp (s v) fun c => ⟨h v c, m.2 v (not_or.2 ⟨c, q⟩)⟩
    choose y q using fun t : T => c2 t (π v) ((pd v _ (t1 t t.2)).trans (Finsupp.single_eq_of_ne fun c => e (g2 v (.inl (c ▸ t.2)))))
    refine e (map_sub_sum_zsmul (g1 (global_mem_of_local_mem (x := π v - ∑ t, (y t).1 • a t) T.finite_toSet (fun t c => h t (t1 t c)) (fun t c => ?_) i))
      fun w c => g2 w (.inr (s w (by_contra fun o => c ?_))))
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨t, c⟩), ← sub_sub]
      exact sub_mem (q ⟨t, c⟩) (sum_mem fun s o => nsmul_mem (a2 s s.2 t c fun e => (Finset.mem_erase.1 o).1 (Subtype.ext e.symm)) _)
    · rw [division_bound_eq_valuation_exponent, map_sub, pd v w o, sum_mem (S := U Sᶜ) (fun (t : T) _ => nsmul_mem (a1 t t.2) _) w o, sub_zero]
  have top : U (S ∪ T)ᶜ ⊔ (V S n ⊔ EtaleChartExtension l) = ⊤ := by
    obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := closed_of_valuation_comparison p z f d1
    choose y q using fun (x : U Sᶜ) (t : T) => c2 t x (x.2 t (t1 t t.2))
    have e1 := lo.trans (exists_common_coordinate_indexing y fun x x' e => t2 _ (sub_mem x.2 x'.2) fun t c => mem_add_subgroup_of_eq
      (by rw [e, sub_sub_sub_cancel_right]) (sub_mem (q x ⟨t, c⟩) (q x' ⟨t, c⟩))).2
    have e2 := low p z (f.union T.finite_toSet)
    rw [Nat.card_fun, Nat.card_fin, Nat.pow_le_pow_iff_right p.one_lt] at e1
    rw [← AddSubgroup.inf_relIndex_right, ← le_antisymm (le_inf A inf_le_right) (inf_le_inf_right _ le_sup_right),
      AddSubgroup.inf_relIndex_right, ← AddSubgroup.relIndex_sup_right, Nat.card_coe_set_eq,
      Set.ncard_union_eq (Set.disjoint_right.2 t1) f T.finite_toSet] at e2
    rw [← AddSubgroup.relIndex_mul_index (le_sup_right (a := U (S ∪ T)ᶜ))] at u1 mem_subfield_of_algebraic_sequence
    refine AddSubgroup.index_eq_one.1 (le_antisymm (Nat.le_of_mul_le_mul_left (mem_subfield_of_algebraic_sequence.trans ((Nat.pow_le_pow_right p.pos ?_).trans
      (e2.trans_eq (mul_one _).symm))) (Nat.pos_of_ne_zero (left_ne_zero_of_mul u1))) (Nat.pos_of_ne_zero (right_ne_zero_of_mul u1)))
    rw [← (units_module_finite L).2 ‹_›]
    change _ ≤ Nat.card S + Nat.card T + _ + 1
    omega
  choose e e1 w tez_100 e2 using fun v => AddSubgroup.mem_sup.1 (top.ge (AddSubgroup.mem_top (π v)))
  refine ⟨a '' T, T.finite_toSet.image a, by rintro _ ⟨t, m, rfl⟩; exact a1 t m, fun P m q => ?_⟩
  have exists_continuous_polynomial_divided_difference : ∀ v ∉ S, (l : ℤ) ∣ valuation_pow_degree_le_of_total_degree_le v (e P) := fun t o => by_contra fun j => by
    have c : t ∈ T := by_contra fun c => j (e1 P t (not_or.2 ⟨o, c⟩) ▸ dvd_zero _)
    have s : ∀ x ∈ U (S ∪ T)ᶜ, ∀ v, valuation_pow_degree_le_of_total_degree_le v x ≠ 0 → v ≠ t → Finsupp.single v 1 ∈ H t := fun x i v y y' => h3 t c v
      ((not_not.1 (mt (i v) y)).imp_right fun b => (exists_graded_valuation_bounds (h v (t1 v b))).2 (a2 t c v b y'))
    have s2 : ∀ v, exists_monic_division_degree_bound (e v) ∈ H t ↔ Finsupp.single v 1 ∈ H t := fun v =>
      ((add_mem_cancel_right (show exists_monic_division_degree_bound (w v) ∈ H t from h1 t c (sup_le_sup_right (ScaledAdjointWitness subset_rfl (power_growth_estimate_of_le_pow t c)) _ (tez_100 v)))).symm.trans
        (show _ ↔ exists_monic_division_degree_bound (π v) ∈ H t by rw [← map_add, e2])).trans ⟨(map_sub_sum_zsmul · fun y b => h3 t c y (.inl (by_contra fun i => b (pd v y i).symm))),
          (map_sub_sum_zsmul · fun y b => h3 t c y (.inl (by_contra fun i => b (pd v y i))))⟩
    obtain ⟨α, β, b⟩ := (Nat.prime_iff_prime_int.1 p).coprime_iff_not_dvd.2 j
    have mul_vec_eq_zero_of_det_ne_zero : Finsupp.single t 1 ∈ H t := mem_add_subgroup_of_eq (by
      rw [Finsupp.smul_single, Finsupp.smul_single, Finsupp.smul_single, ← Finsupp.single_add, nsmul_one, smul_eq_mul, smul_eq_mul, b]) (add_mem (zsmul_mem (h2 t c (.single t 1)) α)
      (zsmul_mem (map_sub_sum_zsmul (d := .single t (valuation_pow_degree_le_of_total_degree_le t (e P))) ((s2 P).2 (h3 t c P (.inr ((exists_graded_valuation_bounds (h P m)).2 (q _ ⟨t, c, rfl⟩))))) fun v y =>
        have i : v ≠ t := fun i => y (i ▸ Finsupp.single_eq_same)
        s _ (e1 P) v (fun g => y ((Finsupp.single_eq_of_ne i).trans g.symm)) i) β))
    exact (h4 t c).elim fun v y => y ((s2 v).1 (gen fun g i => (em (g = t)).elim (· ▸ mul_vec_eq_zero_of_det_ne_zero) (s _ (e1 v) g i)))
  obtain ⟨c, j⟩ := mem_sup_multiples_iff.1 (tez_100 P)
  refine ⟨_, ScaledAdjointWitness subset_rfl n0 j, Finsupp.filter (· ∉ S) ((exists_monic_division_degree_bound (e P)).mapRange (· / (l : ℤ)) (Int.zero_ediv _) + exists_monic_division_degree_bound c),
    uniform_criterion_iff_congruent.2 fun v o => Finsupp.filter_apply_neg (· ∉ S) _ (not_not.2 o), Finsupp.ext fun v => ?_⟩
  rw [Finsupp.add_apply, Finsupp.smul_apply, division_bound_eq_valuation_exponent, Finsupp.filter_apply]
  split_ifs with o
  · rw [graded_piece_le j v o, Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem o m), smul_zero, add_zero]
  · rw [← pd P v o, ← e2, Finsupp.add_apply, Finsupp.mapRange_apply, map_add, map_sub, map_nsmul, division_bound_eq_valuation_exponent, division_bound_eq_valuation_exponent, nsmul_eq_mul,
      nsmul_eq_mul, mul_add, Int.mul_ediv_cancel' (exists_continuous_polynomial_divided_difference v o)]
    ring

end finite_scale_index.InvariantOrthogonalityConditions
