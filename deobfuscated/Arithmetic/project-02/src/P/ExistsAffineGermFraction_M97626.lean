import P.MonicSpecializationBound_M46559

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

theorem finite_inter_compact_of_no_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : AddSubgroup E} (closed : IsClosed (H : Set E)) (line : ∀ v, (∀ t : ℝ, t • v ∈ H) →
      v = 0) {K : Set E}
    (hK : IsCompact K) : (H ∩ K : Set E).Finite := by
  by_contra infinite
  obtain ⟨x₀, -, acc⟩ :=
    Set.Infinite.exists_accPt_of_subset_isCompact infinite hK Set.inter_subset_right
  have mem : x₀ ∈ (H : Set E) := by
    rw [← closed.closure_eq, mem_closure_iff_nhds]
    intro U hU
    obtain ⟨y, hy, -⟩ := accPt_iff_nhds.mp acc U hU
    exact ⟨y, hy.1, hy.2.1⟩
  have small (k : ℕ) : ∃ y ∈ H, y ≠ 0 ∧ ‖y‖ < 1 / ((k : ℝ) + 1) := by
    obtain ⟨y, hy, ne⟩ :=
      accPt_iff_nhds.mp acc _ (Metric.ball_mem_nhds x₀ (Nat.one_div_pos_of_nat (n := k)))
    exact ⟨y - x₀, H.sub_mem hy.2.1 mem, sub_ne_zero.mpr ne, by simpa [dist_eq_norm] using hy.1⟩
  choose x xH x0 xlt using small
  have pos (k : ℕ) : 0 < ‖x k‖ := norm_pos_iff.mpr (x0 k)
  have sphere (k : ℕ) : ‖x k‖⁻¹ • x k ∈ Metric.sphere (0 : E) 1 := by
    simp [norm_smul, (pos k).ne']
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨v, wed_100, φ, hφ, lim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq sphere
  have h_loc_23744 : Filter.Tendsto (fun k => ‖x (φ k)‖) Filter.atTop (nhds 0) :=
    (squeeze_zero (fun k => (pos k).le) (fun k => (xlt k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
  have zero : v = 0 := by
    refine line v fun t => ?_
    have theta_product_generator_1 :
      Filter.Tendsto (fun k => (⌊t / ‖x (φ k)‖⌋ : ℝ) * ‖x (φ k)‖) Filter.atTop (nhds t) := by
      have lower : Filter.Tendsto (fun k => t - ‖x (φ k)‖) Filter.atTop (nhds t) := by
        simpa using h_loc_23744.const_sub t
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le lower tendsto_const_nhds (fun k =>
        ?_) fun k => ?_
      · have h := mul_le_mul_of_nonneg_right (Int.sub_one_lt_floor (t / ‖x (φ k)‖)).le
          (pos (φ k)).le
        rwa [sub_mul, div_mul_cancel₀ _ (pos _).ne', one_mul] at h
      · have h := mul_le_mul_of_nonneg_right (Int.floor_le (t / ‖x (φ k)‖)) (pos (φ k)).le
        rwa [div_mul_cancel₀ _ (pos _).ne'] at h
    refine closed.mem_of_tendsto (theta_product_generator_1.smul lim) (Filter.Eventually.of_forall fun k => ?_)
    have h := H.zsmul_mem (xH (φ k)) ⌊t / ‖x (φ k)‖⌋
    rw [← Int.cast_smul_eq_zsmul ℝ] at h
    simpa [smul_smul, mul_assoc, (pos _).ne'] using h
  simp [zero] at wed_100

theorem relative_index_ne_zero {g n : ℕ} (n₀ : n ≠ 0) {H Λ : AddSubgroup (period_coordinate_space (Fin g))}
    (closed : IsClosed (H : Set (period_coordinate_space (Fin g)))) (line : ∀ v, (∀ t : ℝ, t • v ∈ H) →
      v = 0) (le : Λ ≤ H)
    (lattice : ∀ l, n • period_lattice_vector l ∈ Λ) : Λ.relIndex H ≠ 0 := by
  have padic_norm_nat_cast_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero n₀)
  have := (finite_inter_compact_of_no_line closed line (isCompact_closedBall
    (0 : period_coordinate_space (Fin g)) n)).to_subtype
  have bound (a : ℝ) : |a - n * (⌊a / n⌋ : ℝ)| ≤ n := by
    have h₁ := mul_le_mul_of_nonneg_right (Int.sub_one_lt_floor (a / n)).le padic_norm_nat_cast_pos.le
    have h₂ := mul_le_mul_of_nonneg_right (Int.floor_le (a / n)) padic_norm_nat_cast_pos.le
    rw [sub_mul, div_mul_cancel₀ _ padic_norm_nat_cast_pos.ne', one_mul] at h₁
    rw [div_mul_cancel₀ _ padic_norm_nat_cast_pos.ne'] at h₂
    rw [abs_le]
    constructor <;> linarith
  have : Finite (H ⧸ Λ.addSubgroupOf H) := by
    refine Finite.of_surjective
      (fun k : ((H : Set (period_coordinate_space (Fin g))) ∩ Metric.closedBall 0 n : Set _) =>
        (QuotientAddGroup.mk (⟨k.1, k.2.1⟩ : H) : H ⧸ Λ.addSubgroupOf H)) fun q => ?_
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    let l : (Fin g → ℤ) × (Fin g → ℤ) := (fun i => ⌊x.1.1 i / n⌋, fun i => ⌊x.1.2 i / n⌋)
    refine ⟨⟨x.1 - n • period_lattice_vector l, H.sub_mem x.2 (le (lattice l)), ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
      refine ⟨(pi_norm_le_iff_of_nonneg padic_norm_nat_cast_pos.le).mpr fun i => ?_,
        (pi_norm_le_iff_of_nonneg padic_norm_nat_cast_pos.le).mpr fun i => ?_⟩
      · simpa [period_lattice_vector, l] using bound (x.1.1 i)
      · simpa [period_lattice_vector, l] using bound (x.1.2 i)
    · rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
      simpa using lattice l
  exact AddSubgroup.index_ne_zero_of_finite

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : period_coordinate_space (Fin g) →ₗ[ℝ] period_coordinate_space (Fin g)} {T : period_coordinate_space (Fin c) →ₗ[ℝ] period_coordinate_space
    (Fin g)} {Λ : AddSubgroup (period_coordinate_space (Fin g))}

private theorem linear_independent_lattice_characters {ι : Type} (y : ι → period_coordinate_space (Fin g))
    (hy : ∀ i j, y i - y j ∈ period_subgroup_transform Λ → i = j) :
    LinearIndependent ℂ fun i (l : Λ) => complex_phase (2 * real_pairing (y i) l.1) := by
  let χ : ι → Multiplicative Λ →* ℂ := fun i =>
    { toFun := fun l => complex_phase (2 * real_pairing (y i) l.toAdd.1)
      map_one' := by simp [real_pairing, complex_phase]
      map_mul' := fun l l' => by simp [real_pairing_add_right_1, mul_add, complex_phase_add] }
  suffices inj :
    Function.Injective χ from (linearIndependent_monoidHom (Multiplicative Λ) ℂ).comp χ inj
  refine fun i j e => hy i j fun l hl =>
    integer_of_phase_two_mul_eq_one (r := real_pairing (y i - y j) l) ?_
  have e' : complex_phase (2 * real_pairing (y i) l) = complex_phase (2 * real_pairing (y j) l) := by
    simpa only [χ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] using DFunLike.congr_fun e
      (.ofAdd ⟨l, hl⟩)
  have sum : ((2 * real_pairing (y i - y j) l : ℝ) : ℂ) + 2 * real_pairing
    (y j) l = 2 * real_pairing (y i) l := by
    rw [sub_eq_add_neg, real_pairing_add_left, real_pairing_neg_left]
    push_cast
    ring
  exact mul_right_cancel₀ (complex_phase_ne_zero _) ((complex_phase_add _ _).symm.trans
    ((congrArg complex_phase sum).trans (e'.trans (one_mul _).symm)))

private noncomputable def exists_affine_germ_fraction (g δ : ℕ) : (Fin g → ℤ) × (Fin g → ℤ) →+ period_coordinate_space (Fin g) :=
  .mk' (fun l => (δ : ℝ)⁻¹ • period_lattice_vector l) fun l l' => by rw [period_lattice_vector_add, smul_add]

private theorem lattice_nsmul_hom (g δ : ℕ) :
    (nsmulAddMonoidHom (α := (Fin g → ℤ) × (Fin g → ℤ)) δ).range.index = δ ^ (2 * g) := by
  simp [AddSubgroup.index_range_nsmul, two_mul]

private theorem lattice_le_period_dual (le : Λ ≤ finite_place_lattice g) :
    finite_place_lattice g ≤ period_subgroup_transform Λ := by
  rintro _ ⟨l, rfl⟩ y hy
  obtain ⟨l', rfl⟩ := le hy
  exact ⟨_, real_pairing_period_vectors l l'⟩

private theorem period_dual_index_product (δ₀ : δ ≠ 0) (le : Λ ≤ finite_place_lattice g)
    (exponent : ∀ l, δ • period_lattice_vector l ∈ Λ) :
    (finite_place_lattice g).relIndex (period_subgroup_transform Λ) * ((period_subgroup_transform Λ).comap (exists_affine_germ_fraction g δ)).index =
      δ ^ (2 * g) := by
  have δ₁ : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 δ₀
  have h₁ : period_subgroup_transform Λ ≤ (exists_affine_germ_fraction g δ).range := fun y hy => by
    obtain ⟨l, hl⟩ :=
      exists_lattice_vector_of_integral_pairing (x := (δ : ℝ) • y) fun l =>
      (hy _ (exponent l)).elim fun n e => ⟨-n, by
      rw [real_pairing_smul_right_2, ← real_pairing_smul_left_1, real_pairing_skew_2,
        Nat.cast_smul_eq_nsmul, e, Int.cast_neg]⟩
    exact ⟨l, ((eq_inv_smul_iff₀ δ₁).2 hl).symm⟩
  have h₂ : (finite_place_lattice g).comap (exists_affine_germ_fraction g δ) = (nsmulAddMonoidHom δ).range := by
    refine AddSubgroup.ext fun m => exists_congr fun l => ((eq_inv_smul_iff₀ δ₁).trans ?_)
    simp only [AddMonoidHom.mk'_apply, nsmulAddMonoidHom_apply, period_lattice_vector, Prod.ext_iff,
      funext_iff, Prod.smul_fst,
      Prod.smul_snd, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
    norm_cast
  rw [← lattice_nsmul_hom, ← h₂,
    ← AddSubgroup.relIndex_mul_index (AddSubgroup.comap_mono (lattice_le_period_dual le)),
    AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self h₁]

theorem periodic_germ_independence (h : is_period_matrix Ω) (hN : Even N) (N₀ : N ≠ 0) (q₀ : q ≠ 0) (δ₀ : δ ≠ 0)
    (le : Λ ≤ finite_place_lattice g)
    (exponent : ∀ l, δ • period_lattice_vector l ∈ Λ) {α : Type} [Fintype α] {F : α → period_coordinate_space (Fin g) →
      ℂ} (integral_of_derivation_valuation_bounds : ∀ i, period_transformation_law Ω q (F i))
    (period : ∀ i, ∀ l ∈ Λ, stable_of_integral_pairing q ((N : ℝ) • l) (F i) = F i)
      (hi : LinearIndependent ℂ F) :
    Fintype.card α ≤ (q * N ^ 2) ^ g * (finite_place_lattice g).relIndex (period_subgroup_transform Λ) := by
  classical
  have q₁ : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q₀
  have N₁ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have δ₁ : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 δ₀
  have index := period_dual_index_product δ₀ le exponent
  set D := (period_subgroup_transform Λ).comap (exists_affine_germ_fraction g δ)
  have D₀ : D.index ≠ 0 := right_ne_zero_of_mul (index ▸ pow_ne_zero _ δ₀)
  let := AddSubgroup.fintypeOfIndexNeZero D₀
  let y : _ ⧸ D → period_coordinate_space (Fin g) := fun x => exists_affine_germ_fraction g δ x.out
  let G : (_ ⧸ D) × α → period_coordinate_space (Fin g) → ℂ :=
    fun p => stable_of_integral_pairing q ((q * N : ℝ)⁻¹ • y p.1) (F p.2)
  have primitive_root_mul_conjugate : ∀ p, ∀ l ∈ Λ, stable_of_integral_pairing q ((N : ℝ) • l) (G p) = complex_phase
    (2 * real_pairing (y p.1) l) • G p := fun p l hl => by
    simp only [G]
    conv_rhs => rw [← period p.2 l hl]
    rw [phase_translate_comp, phase_translate_comp, smul_smul, ← complex_phase_add,
      add_comm ((N : ℝ) • l), real_pairing_skew_2 ((N : ℝ) • l), real_pairing_smul_left_1,
      real_pairing_smul_right_2]
    congr 2
    push_cast
    field_simp
    ring
  have sec : ∀ p, Wei_100 (N * δ) Ω q (G p) := fun p => ⟨(integral_of_derivation_valuation_bounds p.2).stable_of_integral_pairing h _, fun l => by
    rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul ℝ δ, primitive_root_mul_conjugate p _ (exponent l),
      ← Nat.cast_smul_eq_nsmul ℝ δ,
      show y p.1 = (δ : ℝ)⁻¹ • period_lattice_vector p.1.out from rfl, real_pairing_smul_left_1,
        real_pairing_smul_right_2, inv_mul_cancel_left₀ δ₁,
      real_pairing_period_vectors, Complex.ofReal_intCast, complex_phase_even,
        one_smul]⟩
  have indep : LinearIndependent ℂ G := Fintype.linearIndependent_iff.2 fun c hc => by
    have χ := linear_independent_lattice_characters (Λ := Λ) y fun x x' e => by
      rw [← x.out_eq, ← x'.out_eq]
      exact (QuotientAddGroup.eq.2 (by rwa [AddSubgroup.mem_comap, neg_add_eq_sub, map_sub])).symm
    have zero : ∀ a x, ∑ i, c (x, i) * G (x, i) a = 0 :=
      fun a => Fintype.linearIndependent_iff.1 χ _ (funext fun l => by
      have e := congrArg (complex_phase (q * real_pairing ((N : ℝ) • l.1) a) * ·)
        (congrFun hc (a + (N : ℝ) • l.1))
      have e' : ∀ p, complex_phase (q * real_pairing ((N : ℝ) • l.1) a) * G p
        (a + (N : ℝ) • l.1) = complex_phase (2 * real_pairing (y p.1) l) * G p a :=
        fun p => congrFun (primitive_root_mul_conjugate p l l.2) a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        mul_left_comm (complex_phase _), e',
        Fintype.sum_prod_type, Pi.zero_apply, mul_zero] at e
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc,
        mul_comm (G _ a),
        Pi.zero_apply] using e)
    rintro ⟨x, i⟩
    refine Fintype.linearIndependent_iff.1 hi (fun i => c (x, i)) (funext fun a => ?_) i
    have e := zero (a - (q * N : ℝ)⁻¹ • y x) x
    simp only [G, stable_of_integral_pairing, sub_add_cancel, mul_left_comm (c _), ← Finset.mul_sum] at e
    simpa using (mul_eq_zero.1 e).resolve_left (complex_phase_ne_zero _)
  have count := Wei_100.elliptic_relation_descent h (hN.mul_right δ) (mul_ne_zero N₀ δ₀) q₀ sec indep
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← AddSubgroup.index, Fintype.card_fin,
    mul_pow N, ← mul_assoc,
    mul_pow, ← pow_mul, ← index, ← mul_assoc, mul_comm D.index] at count
  exact Nat.le_of_mul_le_mul_right count D₀.bot_lt

theorem sq_rel_index_period_transform_le (δ₀ : δ ≠ 0) (le : Λ ≤ finite_place_lattice g) (exponent : ∀ l,
    δ • period_lattice_vector l ∈ Λ) :
    (finite_place_lattice g).relIndex (period_subgroup_transform Λ) ≠ 0 ∧
      (finite_place_lattice g).relIndex (period_subgroup_transform Λ) ^ 2 ≤ Λ.relIndex (period_subgroup_transform Λ) := by
  have h₁ := left_ne_zero_of_mul ((period_dual_index_product δ₀ le exponent).trans_ne
    (pow_ne_zero _ δ₀))
  have h₂ : Λ.relIndex (finite_place_lattice g) ≠ 0 := by
    rw [finite_place_lattice, ← AddSubgroup.index_comap]
    refine ne_zero_of_dvd_ne_zero ((lattice_nsmul_hom g δ).trans_ne (pow_ne_zero _ δ₀))
      (AddSubgroup.index_dvd_of_le ?_)
    rintro _ ⟨l, rfl⟩
    rw [AddSubgroup.mem_comap, nsmulAddMonoidHom_apply, map_nsmul]
    exact exponent l
  refine ⟨h₁, ?_⟩
  rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ le (lattice_le_period_dual le), sq]
  refine Nat.mul_le_mul_right _ ?_
  let := AddSubgroup.fintypeOfIndexNeZero h₁
  let := AddSubgroup.fintypeOfIndexNeZero h₂
  let L := finite_place_lattice g
  have χ := linear_independent_lattice_characters (Λ := L) (fun x : period_subgroup_transform Λ ⧸ L.addSubgroupOf _ =>
    x.out.1) fun x x' e => by
    rw [← x.out_eq, ← x'.out_eq]
    obtain ⟨l, hl⟩ := exists_lattice_vector_of_integral_pairing fun l => (e _ ⟨l, rfl⟩).elim fun n e =>
      ⟨-n, by
      rw [real_pairing_skew_2, Int.cast_neg, ← e]
      rfl⟩
    refine (QuotientAddGroup.eq.2 (AddSubgroup.mem_addSubgroupOf.2 ?_)).symm
    exact ⟨l, by simpa [neg_add_eq_sub] using hl.symm⟩
  have indep : LinearIndependent ℂ fun (x : period_subgroup_transform Λ ⧸ L.addSubgroupOf _)
    (z : L ⧸ Λ.addSubgroupOf L) =>
      complex_phase (2 * real_pairing x.out.1 z.out.1) := by
    refine .of_comp (LinearMap.funLeft ℂ ℂ QuotientAddGroup.mk) ?_
    convert χ using 1
    funext x l
    obtain ⟨m, hm⟩ := QuotientAddGroup.mk_out_eq_add (Λ.addSubgroupOf L) l
    obtain ⟨n, hn⟩ := x.out.2 _ m.2
    refine complex_phase_eq_of_even_shift_1 n ?_
    rw [hm, AddSubgroup.coe_add, real_pairing_add_right_1,
      show real_pairing x.out.1 m.1.1 = n from hn]
    push_cast
    ring
  simpa only [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, AddSubgroup.relIndex,
    AddSubgroup.index]
    using indep.fintype_card_le_finrank

end NumberFieldEmbeddings_1

end
