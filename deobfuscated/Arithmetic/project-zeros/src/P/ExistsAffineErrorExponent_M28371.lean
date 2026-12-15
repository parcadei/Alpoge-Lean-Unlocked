module
public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.JointUniformizationModulusBound_M61650
public import P.ResidueAlgebraMapMul_M37888
public import P.FrameReciprocalIdentity_M84813
public import P.MixedRadixLt_M24918
public import P.FiniteUnionLeSum_M41619

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasures.GaloisPrimeMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem modular_affine_samples_injective {a M N : ℕ} [NeZero a] [NeZero M] (hN : N = a * M) {z z' : ZMod a} {h h' : ZMod M}
    (he : ((z.val + a * h.val : ℕ) : ZMod N) = ((z'.val + a * h'.val : ℕ) : ZMod N)) : z = z' ∧ h = h' := by
  subst hN
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have bound : ∀ (y : ZMod a) (k : ZMod M), y.val + a * k.val < a * M := fun y k => by
    have hy := ZMod.val_lt y
    have hk := ZMod.val_lt k
    calc y.val + a * k.val < a + a * k.val := by omega
      _ = a * (k.val + 1) := by ring
      _ ≤ a * M := Nat.mul_le_mul_left _ hk
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (bound z h), Nat.mod_eq_of_lt (bound z' h')] at he
  have hz : z.val = z'.val := by
    have := congrArg (· % a) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt z),
      Nat.mod_eq_of_lt (ZMod.val_lt z')] at this
    exact this
  have hh : h.val = h'.val := by
    have := congrArg (· / a) he
    simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (ZMod.val_lt z),
      Nat.div_eq_of_lt (ZMod.val_lt z'), zero_add] at this
    exact this
  exact ⟨ZMod.val_injective _ hz, ZMod.val_injective _ hh⟩

theorem residue_specialization_eq_cast (E : BlowupSequenceOpenCover L) (r : ℕ) {q : ℕ} (Y : characteristic_locus → mem_of_coordinate_extension E.w.D q) (o : characteristic_locus) (j : E.w.D) :
    E.exists_residue_specialization r Y o j = ((Y o j).val : ZMod (E.P ^ r)) := by
  show (((E.w.is_transcendence_basis_sum_elim 1).repr (exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (Y o)) j : ℤ) : ZMod (E.P ^ r)) = _
  rw [repr_lift_apply]
  exact Int.cast_natCast _

theorem exists_affine_error_exponent (k : ℕ) : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
  refine ⟨k + 2, fun E hE => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have pol_110 : (1 : ℝ) ≤ E.sc.T := by linarith [E.sc.hundred_le_thirtieth_power]
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith [E.number_field_measure_eq]
  have h_le_5802 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ map_zeta_ratio (by omega)) hZT
  have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.log_terms_le_fractional_powers.1.1.1
  have hme_102 : E.sc.T ^ (k + 2) ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ pol_110 hcR
  have h_loc_18580 : 0 < E.sc.T := by linarith
  calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ (k + 2))⁻¹ * E.sc.T ^ 2 := by
        gcongr
        exact he.trans (inv_anti₀ (by positivity) hme_102)
    _ = (E.sc.T ^ k)⁻¹ := by
        rw [pow_add]
        field_simp
    _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) h_le_5802 k)

theorem exists_residue_lift_1 (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] [DecidableEq ι] (r e : ℕ) (twisted_real_part_cosine_bound : r ≤ e)
    (X : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e))
    (H H' : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e))
    (hU : siegel_uniformization_1 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    siegel_uniformization_1 (exi_114 (E.add_residue_representatives (E.combine_residues_mod_target r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.add_residue_representatives X Y)) (E.add_residue_representatives X Y)) := by
  have h_loc_11407 : NeZero (E.P ^ r) := ⟨fun h => NeZero.ne (E.P ^ e * E.Υ ^ 2)
    (by rw [show e = r + (e - r) by omega, pow_add, h, zero_mul, zero_mul])⟩
  have hN : E.P ^ e * E.Υ ^ 4 = E.P ^ r * (E.P ^ (e - r) * E.Υ ^ 4) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' twisted_real_part_cosine_bound]
  have hdvd : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ twisted_real_part_cosine_bound
  have h_loc_24136 : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right hdvd _
  let g : ZMod (E.P ^ e) →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  let g' : ZMod (E.P ^ e * E.Υ ^ 2) →+* ZMod (E.P ^ r) := ZMod.castHom h_loc_24136 (ZMod (E.P ^ r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let fueter_polya_count : mem_of_coordinate_extension E.w.D (E.P ^ e) →+ mem_of_coordinate_extension E.w.D (E.P ^ r) := AddMonoidHom.compLeft g.toAddMonoidHom E.w.D
  have h_mem_12 : Function.Surjective fueter_polya_count := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let pair_eq_code_of_equality : ((mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2) × mem_of_coordinate_extension E.w.D (E.P ^ e) × mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ι → mem_of_coordinate_extension E.w.D (E.P ^ e))) × mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) →+
      mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2) × mem_of_coordinate_extension E.w.D (E.P ^ e) × mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4) :=
    ((AddMonoidHom.fst _ _).comp (AddMonoidHom.fst _ _)).prod
      (((AddMonoidHom.fst _ _).comp ((AddMonoidHom.snd _ _).comp (AddMonoidHom.fst _ _))).prod (AddMonoidHom.snd _ _))
  have eq_zero_of_rat_mul_integral : Function.Surjective pair_eq_code_of_equality := by
    rintro ⟨x, y, h⟩
    exact ⟨((x, y, 0, 0), h), by simp [pair_eq_code_of_equality]⟩
  have h0 := siegel_uniformization_1.comp hU (prime_condition_of_surjective pair_eq_code_of_equality eq_zero_of_rat_mul_integral)
  let ψ : mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2) × mem_of_coordinate_extension E.w.D (E.P ^ e) × mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4) →
      mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2) × mem_of_coordinate_extension E.w.D (E.P ^ e) × mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4) :=
    fun q => (fun j => q.1 j + (((q.2.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2)), q.2.1, q.2.2)
  have hψ : Function.Bijective ψ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    rintro ⟨x, y, h⟩ ⟨x', y', h'⟩ he
    simp only [ψ, Prod.mk.injEq] at he
    obtain ⟨hx, rfl, rfl⟩ := he
    have : x = x' := funext fun j => add_right_cancel (congrFun hx j)
    subst this
    rfl
  have h1 := siegel_uniformization_1.comp h0 (uniform_fibers_of_equiv (Equiv.ofBijective ψ hψ))
  let f2 : mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2) × mem_of_coordinate_extension E.w.D (E.P ^ e) × mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4) →+
      mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2) × mem_of_coordinate_extension E.w.D (E.P ^ r) × mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4) :=
    (AddMonoidHom.id _).prodMap (fueter_polya_count.prodMap (AddMonoidHom.id _))
  have hf2 : Function.Surjective f2 := by
    rintro ⟨x, y, h⟩
    obtain ⟨y', hy'⟩ := h_mem_12 y
    exact ⟨(x, y', h), by simp [f2, hy']⟩
  have h2 := siegel_uniformization_1.comp h1 (prime_condition_of_surjective f2 hf2)
  let φ : mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2) × mem_of_coordinate_extension E.w.D (E.P ^ r) × mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4) →
      mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 4) × mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2) := fun q =>
    (fun j => (((q.2.1 j - g' (q.1 j)).val + E.P ^ r * (q.2.2 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) +
      (((q.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), q.1)
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, z, h⟩ ⟨u', z', h'⟩ he
      simp only [φ, Prod.mk.injEq] at he
      obtain ⟨hw, rfl⟩ := he
      have key : ∀ j, z j - g' (u j) = z' j - g' (u j) ∧ h j = h' j := fun j =>
        modular_affine_samples_injective hN (add_right_cancel (congrFun hw j))
      have hz : z = z' := funext fun j => sub_left_inj.mp (key j).1
      have hh : h = h' := funext fun j => (key j).2
      subst hz
      subst hh
      rfl
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card]
      rw [hN, mul_pow]
      ring
  have h3 := siegel_uniformization_1.comp h2 (uniform_fibers_of_equiv (Equiv.ofBijective φ hφ))
  convert h3 using 1
  funext ω
  refine Prod.ext ?_ rfl
  funext j
  show (((E.exists_residue_specialization r (fun ω j => -X ω j) ω j).val + E.P ^ r * (H' ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) +
      (((X ω j + (((Y ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2))).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) =
    (((g (Y ω j) - g' (X ω j + (((Y ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2)))).val + E.P ^ r * (H' ω j).val : ℕ) :
        ZMod (E.P ^ e * E.Υ ^ 4)) +
      (((X ω j + (((Y ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2))).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))
  congr 4
  rw [residue_specialization_eq_cast, map_add, map_natCast]
  simp only [g, g', ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [show (((-X ω j).val : ℕ) : ZMod (E.P ^ r)) = ZMod.cast (-X ω j) from (ZMod.cast_eq_val _).symm,
    ZMod.cast_neg h_loc_24136, ZMod.cast_eq_val]
  ring

theorem exists_uniform_residue_lift_1 (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] [DecidableEq ι] (r e : ℕ) (twisted_real_part_cosine_bound : r ≤ e)
    (X : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e))
    (H H' : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e))
    (hU : siegel_uniformization_1 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    siegel_uniformization_1 (E.combine_residues_mod_target r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) := by
  have : NeZero (E.P ^ r) := ⟨fun h => NeZero.ne (E.P ^ e * E.Υ ^ 2)
    (by rw [show e = r + (e - r) by omega, pow_add, h, zero_mul, zero_mul])⟩
  have hdvd : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right (pow_dvd_pow _ twisted_real_part_cosine_bound) _
  let f : ((mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2) × mem_of_coordinate_extension E.w.D (E.P ^ e) × mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ι → mem_of_coordinate_extension E.w.D (E.P ^ e))) × mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) →+
      mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2) × mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4) :=
    (-((AddMonoidHom.fst _ _).comp (AddMonoidHom.fst _ _))).prod (AddMonoidHom.snd _ _)
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    exact ⟨((-y, 0, 0, 0), v), by simp [f]⟩
  have hu := siegel_uniformization_1.comp hU (prime_condition_of_surjective f hf)
  have h_loc_7251 : siegel_uniformization_1 (exi_114 (fun ω j => -X ω j) H') := by
    convert hu using 1
    funext ω
    rfl
  have hp := ArithmeticVolume_5.residue_specialization_uniformization E r hdvd _ H' h_loc_7251
  have key : ∀ (N' : ℕ) [NeZero N'], E.P ^ r * (E.P ^ (e - r) * E.Υ ^ 4) = N' →
      siegel_uniformization_1 (fun o (j : E.w.D) => ((((E.exists_residue_specialization r (fun ω j => -X ω j) o j).val + E.P ^ r * (H' o j).val : ℕ)) : ZMod N')) := by
    intro N' _ hN
    subst hN
    exact (EquivariantArithmeticFamily.exists_uniform_affine_relation_bound_1 (E.exists_residue_specialization r (fun ω j => -X ω j)) H' hp).1
  exact key (E.P ^ e * E.Υ ^ 4) (by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' twisted_real_part_cosine_bound])

theorem conjugate_integer_family_ne : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ (e : ℕ) (W : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 4))
    (U : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2)), siegel_uniformization_1 W →
    thi_100 (fun o => E.w.conjugate_integer_family 1 W o ≠ E.w.conjugate_integer_family 1 (E.add_residue_representatives W U) o + (-1) * E.w.conjugate_integer_family 1 U o) ≤ E.sc.τ / 8 := by
  refine ⟨1, fun E hE e W U hW => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have h_le_6670 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hQ : E.P ^ e * E.Υ ^ 2 ≤ E.P ^ e * E.Υ ^ 4 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_le_6670 (by norm_num))
  have h_le_8379 : E.P ^ e * E.Υ ^ 4 = E.P ^ e * E.Υ ^ 2 * E.Υ ^ 2 := by ring
  have himp : ∀ o, E.w.conjugate_integer_family 1 W o ≠ E.w.conjugate_integer_family 1 (E.add_residue_representatives W U) o + (-1) * E.w.conjugate_integer_family 1 U o →
      ∃ j ∈ (Finset.univ : Finset E.w.D), E.P ^ e * E.Υ ^ 4 - E.P ^ e * E.Υ ^ 2 ≤ (W o j).val := by
    intro o ho
    by_contra hno
    push Not at hno
    apply ho
    have wed_100 : ∀ j, (E.add_residue_representatives W U o j).val = (W o j).val + (U o j).val := by
      intro j
      have h1 := hno j (Finset.mem_univ _)
      have h2 := ZMod.val_lt (U o j)
      simp only [BlowupSequenceOpenCover.add_residue_representatives]
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (U o j).val < E.P ^ e * E.Υ ^ 4),
        Nat.mod_eq_of_lt (by omega)]
    simp only [Quantitative_1.FlatUltrafilterModel.conjugate_integer_family, com_125.Field.exists_uniform_adjoint_residual_bound, wed_100, Nat.cast_add, add_smul, Finset.sum_add_distrib]
    ring
  refine (com_125.ModularMeasure_12.event_weight_mono himp).trans ?_
  refine (com_125.Field.PrimeResidue_3.finite_union_le_sum _ _).trans ?_
  have hj : ∀ j, thi_100 (fun o => E.P ^ e * E.Υ ^ 4 - E.P ^ e * E.Υ ^ 2 ≤ (W o j).val) ≤
      ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) / ((E.P ^ e * E.Υ ^ 4 : ℕ) : ℝ) := by
    intro j
    have h_loc_6421 : siegel_uniformization_1 (fun o => W o j) := by
      have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : E.w.D => ZMod (E.P ^ e * E.Υ ^ 4)) j) :=
        fun y => ⟨fun _ => y, rfl⟩
      have := siegel_uniformization_1.comp hW (prime_condition_of_surjective _ hs)
      convert this using 1
      funext o
      rfl
    have := com_125.ModularMeasure_12.uniform_upper_tail_le h_loc_6421 (E.P ^ e * E.Υ ^ 4 - E.P ^ e * E.Υ ^ 2)
    rwa [Nat.sub_sub_self hQ] at this
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨⟨-, hτ⟩, hW'⟩ := E.log_terms_le_fractional_powers.1
  obtain ⟨-, -, h_loc_22088, h_le_6179, -⟩ := hW'
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_thirtieth_power
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by norm_num) hcR
  have h_loc_2699 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ (by linarith) (by omega)) h_loc_22088
  have analytic_polynomial_condition_of_special_linear : 0 < E.g.β := by linarith
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) h_le_6179
  have hY : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.lower_scale_sq_le_prime_pow
    simp only [BlowupSequenceOpenCover.Υ, Nat.cast_pow]
    exact this
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have h5 := E.five_le_of_matrix_bound
    have ten_101 := E.pow_le
    have hlt : Fintype.card E.w.D < (E.p.1.P : ℕ) ^ Fintype.card E.w.D := Nat.lt_pow_self (by omega)
    have : (Fintype.card E.w.D : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast hlt.le
    have int_109 : E.Z ≤ E.sc.T := by simpa using hZT
    linarith
  have h_lt_703 : (0 : ℝ) < ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) := by
    have : 0 < E.P ^ e * E.Υ ^ 2 := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have h_lt_1171 : (0 : ℝ) < (E.Υ : ℝ) := by exact_mod_cast h_le_6670
  have h_loc_12721 : ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) / ((E.P ^ e * E.Υ ^ 4 : ℕ) : ℝ) = 1 / (E.Υ : ℝ) ^ 2 := by
    have hc : ((E.P ^ e * E.Υ ^ 4 : ℕ) : ℝ) = ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 := by
      rw [h_le_8379]
      push_cast
      ring
    rw [hc]
    field_simp
  rw [h_loc_12721]
  have h_mem_831 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have h_le_5311 : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
    have h1 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
    have h2 : (E.g.β * E.sc.T) ^ 2 ≤ (E.Υ : ℝ) := h1.trans hY
    calc (E.g.β * E.sc.T) ^ 4 = ((E.g.β * E.sc.T) ^ 2) ^ 2 := by ring
      _ ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have h_loc_21296 : 1 ≤ E.sc.τ * E.g.β := by
    have := mul_le_mul_of_nonneg_right hτ analytic_polynomial_condition_of_special_linear.le
    rwa [inv_mul_cancel₀ analytic_polynomial_condition_of_special_linear.ne'] at this
  calc (Fintype.card E.w.D : ℝ) * (1 / (E.Υ : ℝ) ^ 2) ≤ E.sc.T * (1 / (E.g.β * E.sc.T) ^ 4) := by
        apply mul_le_mul hd _ (by positivity) (by linarith)
        exact one_div_le_one_div_of_le (by positivity) h_le_5311
    _ ≤ E.sc.τ / 8 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have hbt : 100 ≤ E.g.β * E.sc.T := by nlinarith
        have h3 : 8 * (E.g.β * E.sc.T) ≤ (E.g.β * E.sc.T) ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hbt 3]
        have h4 : 0 < E.sc.T := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h_loc_21296 (by positivity : (0:ℝ) ≤ (E.g.β * E.sc.T) ^ 4 / E.g.β)]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasures.GaloisPrimeMeasure

end
