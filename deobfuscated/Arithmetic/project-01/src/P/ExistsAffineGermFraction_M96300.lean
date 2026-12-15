import P.CompatibleSelfAdjointProjection_M42869

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : V (Fin g) →ₗ[ℝ] V (Fin g)} {T : V (Fin c) →ₗ[ℝ] V (Fin g)} {Λ : AddSubgroup (V (Fin g))}

private theorem linear_independent_lattice_characters {ι : Type} (y : ι → V (Fin g))
    (hy : ∀ i j, y i - y j ∈ period_subgroup_transform Λ → i = j) :
    LinearIndependent ℂ fun i (l : Λ) => ex (2 * sym (y i) l.1) := by
  let χ : ι → Multiplicative Λ →* ℂ := fun i =>
    { toFun := fun l => ex (2 * sym (y i) l.toAdd.1)
      map_one' := by simp [sym, ex]
      map_mul' := fun l l' => by simp [AdjointGeneratingTriple.sym_add_right_1, mul_add, AdjointGeneratingTriple.determinant_product_equations_add] }
  suffices inj : Function.Injective χ from (linearIndependent_monoidHom (Multiplicative Λ) ℂ).comp χ inj
  refine fun i j e => hy i j fun l hl => exists_int_of_ex_two_mul_eq_one (r := sym (y i - y j) l) ?_
  have e' : ex (2 * sym (y i) l) = ex (2 * sym (y j) l) := by
    simpa only [χ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] using DFunLike.congr_fun e (.ofAdd ⟨l, hl⟩)
  have sum : ((2 * sym (y i - y j) l : ℝ) : ℂ) + 2 * sym (y j) l = 2 * sym (y i) l := by
    rw [sub_eq_add_neg, AdjointGeneratingTriple.sym_add_left_2, AdjointGeneratingTriple.sym_neg_left]
    push_cast
    ring
  exact mul_right_cancel₀ (AdjointGeneratingTriple.ex_pow_succ_ne_zero _) ((AdjointGeneratingTriple.determinant_product_equations_add _ _).symm.trans ((congrArg ex sum).trans (e'.trans (one_mul _).symm)))

private noncomputable def exists_affine_germ_fraction (g δ : ℕ) : (Fin g → ℤ) × (Fin g → ℤ) →+ V (Fin g) :=
  .mk' (fun l => (δ : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier l) fun l l' => by rw [AdjointGeneratingTriple.weierstrass_p_add, smul_add]

private theorem lattice_nsmul_hom (g δ : ℕ) :
    (nsmulAddMonoidHom (α := (Fin g → ℤ) × (Fin g → ℤ)) δ).range.index = δ ^ (2 * g) := by
  simp [AddSubgroup.index_range_nsmul, two_mul]

private theorem lattice_le_period_dual (le : Λ ≤ finite_place_lattice g) : finite_place_lattice g ≤ period_subgroup_transform Λ := by
  rintro _ ⟨l, rfl⟩ y hy
  obtain ⟨l', rfl⟩ := le hy
  exact ⟨_, AdjointGeneratingTriple.sym_lattice_embedding l l'⟩

private theorem period_dual_index_product (δ₀ : δ ≠ 0) (le : Λ ≤ finite_place_lattice g) (exponent : ∀ l, δ • exists_kernel_vector_or_bounded_multiplier l ∈ Λ) :
    (finite_place_lattice g).relIndex (period_subgroup_transform Λ) * ((period_subgroup_transform Λ).comap (exists_affine_germ_fraction g δ)).index = δ ^ (2 * g) := by
  have δ₁ : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 δ₀
  have h₁ : period_subgroup_transform Λ ≤ (exists_affine_germ_fraction g δ).range := fun y hy => by
    obtain ⟨l, hl⟩ := exists_lattice_preimage_of_integral_pairings (x := (δ : ℝ) • y) fun l => (hy _ (exponent l)).elim fun n e => ⟨-n, by
      rw [AdjointGeneratingTriple.sym_smul_right_2, ← AdjointGeneratingTriple.sym_smul_left, AdjointGeneratingTriple.sym_skew, Nat.cast_smul_eq_nsmul, e, Int.cast_neg]⟩
    exact ⟨l, ((eq_inv_smul_iff₀ δ₁).2 hl).symm⟩
  have h₂ : (finite_place_lattice g).comap (exists_affine_germ_fraction g δ) = (nsmulAddMonoidHom δ).range := by
    refine AddSubgroup.ext fun m => exists_congr fun l => ((eq_inv_smul_iff₀ δ₁).trans ?_)
    simp only [AddMonoidHom.mk'_apply, nsmulAddMonoidHom_apply, exists_kernel_vector_or_bounded_multiplier, Prod.ext_iff, funext_iff, Prod.smul_fst,
      Prod.smul_snd, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
    norm_cast
  rw [← lattice_nsmul_hom, ← h₂, ← AddSubgroup.relIndex_mul_index (AddSubgroup.comap_mono (lattice_le_period_dual le)),
    AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self h₁]

theorem periodic_germ_independence (h : Adj_101 Ω) (hN : Even N) (N₀ : N ≠ 0) (q₀ : q ≠ 0) (δ₀ : δ ≠ 0) (le : Λ ≤ finite_place_lattice g)
    (exponent : ∀ l, δ • exists_kernel_vector_or_bounded_multiplier l ∈ Λ) {α : Type} [Fintype α] {F : α → V (Fin g) → ℂ} (integral_of_derivation_valuation_bounds : ∀ i, DifferentiablePointGerm Ω q (F i))
    (period : ∀ i, ∀ l ∈ Λ, trdeg_of_independent_coordinate_polynomials q ((N : ℝ) • l) (F i) = F i) (hi : LinearIndependent ℂ F) :
    Fintype.card α ≤ (q * N ^ 2) ^ g * (finite_place_lattice g).relIndex (period_subgroup_transform Λ) := by
  classical
  have q₁ : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q₀
  have N₁ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have δ₁ : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 δ₀
  have index := period_dual_index_product δ₀ le exponent
  set D := (period_subgroup_transform Λ).comap (exists_affine_germ_fraction g δ)
  have D₀ : D.index ≠ 0 := right_ne_zero_of_mul (index ▸ pow_ne_zero _ δ₀)
  let := AddSubgroup.fintypeOfIndexNeZero D₀
  let y : _ ⧸ D → V (Fin g) := fun x => exists_affine_germ_fraction g δ x.out
  let G : (_ ⧸ D) × α → V (Fin g) → ℂ := fun p => trdeg_of_independent_coordinate_polynomials q ((q * N : ℝ)⁻¹ • y p.1) (F p.2)
  have primitive_root_mul_conjugate : ∀ p, ∀ l ∈ Λ, trdeg_of_independent_coordinate_polynomials q ((N : ℝ) • l) (G p) = ex (2 * sym (y p.1) l) • G p := fun p l hl => by
    simp only [G]
    conv_rhs => rw [← period p.2 l hl]
    rw [period_uniformization_comp, period_uniformization_comp, smul_smul, ← AdjointGeneratingTriple.determinant_product_equations_add, add_comm ((N : ℝ) • l), AdjointGeneratingTriple.sym_skew ((N : ℝ) • l), AdjointGeneratingTriple.sym_smul_left,
      AdjointGeneratingTriple.sym_smul_right_2]
    congr 2
    push_cast
    field_simp
    ring
  have sec : ∀ p, Wei_100 (N * δ) Ω q (G p) := fun p => ⟨(integral_of_derivation_valuation_bounds p.2).trdeg_of_independent_coordinate_polynomials h _, fun l => by
    rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul ℝ δ, primitive_root_mul_conjugate p _ (exponent l), ← Nat.cast_smul_eq_nsmul ℝ δ,
      show y p.1 = (δ : ℝ)⁻¹ • exists_kernel_vector_or_bounded_multiplier p.1.out from rfl, AdjointGeneratingTriple.sym_smul_left, AdjointGeneratingTriple.sym_smul_right_2, inv_mul_cancel_left₀ δ₁,
      AdjointGeneratingTriple.sym_lattice_embedding, Complex.ofReal_intCast, ex_even_int, one_smul]⟩
  have indep : LinearIndependent ℂ G := Fintype.linearIndependent_iff.2 fun c hc => by
    have χ := linear_independent_lattice_characters (Λ := Λ) y fun x x' e => by
      rw [← x.out_eq, ← x'.out_eq]
      exact (QuotientAddGroup.eq.2 (by rwa [AddSubgroup.mem_comap, neg_add_eq_sub, map_sub])).symm
    have zero : ∀ a x, ∑ i, c (x, i) * G (x, i) a = 0 := fun a => Fintype.linearIndependent_iff.1 χ _ (funext fun l => by
      have e := congrArg (ex (q * sym ((N : ℝ) • l.1) a) * ·) (congrFun hc (a + (N : ℝ) • l.1))
      have e' : ∀ p, ex (q * sym ((N : ℝ) • l.1) a) * G p (a + (N : ℝ) • l.1) = ex (2 * sym (y p.1) l) * G p a :=
        fun p => congrFun (primitive_root_mul_conjugate p l l.2) a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm (ex _), e',
        Fintype.sum_prod_type, Pi.zero_apply, mul_zero] at e
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc, mul_comm (G _ a),
        Pi.zero_apply] using e)
    rintro ⟨x, i⟩
    refine Fintype.linearIndependent_iff.1 hi (fun i => c (x, i)) (funext fun a => ?_) i
    have e := zero (a - (q * N : ℝ)⁻¹ • y x) x
    simp only [G, trdeg_of_independent_coordinate_polynomials, sub_add_cancel, mul_left_comm (c _), ← Finset.mul_sum] at e
    simpa using (mul_eq_zero.1 e).resolve_left (AdjointGeneratingTriple.ex_pow_succ_ne_zero _)
  have count := Wei_100.elliptic_relation_descent h (hN.mul_right δ) (mul_ne_zero N₀ δ₀) q₀ sec indep
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← AddSubgroup.index, Fintype.card_fin, mul_pow N, ← mul_assoc,
    mul_pow, ← pow_mul, ← index, ← mul_assoc, mul_comm D.index] at count
  exact Nat.le_of_mul_le_mul_right count D₀.bot_lt

theorem sq_rel_index_period_transform_le (δ₀ : δ ≠ 0) (le : Λ ≤ finite_place_lattice g) (exponent : ∀ l, δ • exists_kernel_vector_or_bounded_multiplier l ∈ Λ) :
    (finite_place_lattice g).relIndex (period_subgroup_transform Λ) ≠ 0 ∧
      (finite_place_lattice g).relIndex (period_subgroup_transform Λ) ^ 2 ≤ Λ.relIndex (period_subgroup_transform Λ) := by
  have h₁ := left_ne_zero_of_mul ((period_dual_index_product δ₀ le exponent).trans_ne (pow_ne_zero _ δ₀))
  have h₂ : Λ.relIndex (finite_place_lattice g) ≠ 0 := by
    rw [finite_place_lattice, ← AddSubgroup.index_comap]
    refine ne_zero_of_dvd_ne_zero ((lattice_nsmul_hom g δ).trans_ne (pow_ne_zero _ δ₀)) (AddSubgroup.index_dvd_of_le ?_)
    rintro _ ⟨l, rfl⟩
    rw [AddSubgroup.mem_comap, nsmulAddMonoidHom_apply, map_nsmul]
    exact exponent l
  refine ⟨h₁, ?_⟩
  rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ le (lattice_le_period_dual le), sq]
  refine Nat.mul_le_mul_right _ ?_
  let := AddSubgroup.fintypeOfIndexNeZero h₁
  let := AddSubgroup.fintypeOfIndexNeZero h₂
  let L := finite_place_lattice g
  have χ := linear_independent_lattice_characters (Λ := L) (fun x : period_subgroup_transform Λ ⧸ L.addSubgroupOf _ => x.out.1) fun x x' e => by
    rw [← x.out_eq, ← x'.out_eq]
    obtain ⟨l, hl⟩ := exists_lattice_preimage_of_integral_pairings fun l => (e _ ⟨l, rfl⟩).elim fun n e => ⟨-n, by
      rw [AdjointGeneratingTriple.sym_skew, Int.cast_neg, ← e]
      rfl⟩
    refine (QuotientAddGroup.eq.2 (AddSubgroup.mem_addSubgroupOf.2 ?_)).symm
    exact ⟨l, by simpa [neg_add_eq_sub] using hl.symm⟩
  have indep : LinearIndependent ℂ fun (x : period_subgroup_transform Λ ⧸ L.addSubgroupOf _) (z : L ⧸ Λ.addSubgroupOf L) =>
      ex (2 * sym x.out.1 z.out.1) := by
    refine .of_comp (LinearMap.funLeft ℂ ℂ QuotientAddGroup.mk) ?_
    convert χ using 1
    funext x l
    obtain ⟨m, hm⟩ := QuotientAddGroup.mk_out_eq_add (Λ.addSubgroupOf L) l
    obtain ⟨n, hn⟩ := x.out.2 _ m.2
    refine AdjointGeneratingTriple.ex_eq_of_sub_even n ?_
    rw [hm, AddSubgroup.coe_add, AdjointGeneratingTriple.sym_add_right_1, show sym x.out.1 m.1.1 = n from hn]
    push_cast
    ring
  simpa only [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, AddSubgroup.relIndex, AddSubgroup.index]
    using indep.fintype_card_le_finrank

end NumberFieldEmbeddings_1
