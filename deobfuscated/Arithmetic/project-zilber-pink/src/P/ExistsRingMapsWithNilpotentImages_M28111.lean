import P.BoundedLatticePairs_M92253
import P.ValuationPowDegreeLeOfTotalDegreeLe_M24900
import P.ExistsResidueSpecialization_M32274
import P.ExistsIntegralTupleNonvanishing_M09199
import P.SiegelZilberPinkHeightBound_M91952

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.N
open Matrix MvPowerSeries finite_scale_index.valuation_polynomial_data_1 finite_scale_index.IntegralValuations finite_scale_index.dist_le_of_observable_family_close.T Cardinal
variable {V : ValuationSubring ℂ} {p : ℕ}

theorem algebraic_adjoin_of_dimension_gap : SiegelGeometry.ArithmeticMatrixTheory.ProductFieldAutomorphism := SiegelGeometry.ArithmeticMatrixTheory.transformation_condition_of_mem SiegelGeometry.F.siegel_zilber_pink_height_bound_1
theorem scaled_det_eq_of_mem_span {a b : ℂ} (h : a ∈ V) (l : V.valuation b < 1) : V.valuation (a * b) < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 h)).trans_lt l
theorem valuation_int_eq_one_of_not_dvd_1 (hp : p.Prime) (lt : V.valuation p < 1) {n : ℤ} (h : ¬ (p : ℤ) ∣ n) : V.valuation n = 1 :=
  (is_unit_at_iff_valuation_eq_one V (intCast_mem V n)).2 fun z => by
    obtain ⟨a, b, e⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 h
    have := Valuation.map_add_lt _ (scaled_det_eq_of_mem_span (intCast_mem V a) lt) (scaled_det_eq_of_mem_span (intCast_mem V b) z)
    rw [show (a : ℂ) * p + b * n = 1 by exact_mod_cast e, map_one] at this
    exact this.false
theorem valuation_unit_criterion : div_prime_mem_of_fixed := by
  intro V p a hp lt q l h
  haveI : NumberField (⊥ : IntermediateField ℚ ℂ) := {}
  obtain ⟨b, m, e⟩ : ∃ b ∈ (⊥ : IntermediateField ℚ ℂ), V.valuation b = V.valuation a := by_contra fun n => by
    obtain ⟨σ, -, s, t⟩ := SiegelGeometry.ArithmeticMatrixTheory.derivation_of_leibniz_1 ⊥ algebraic_adjoin_of_dimension_gap V hp.ne_zero lt (mem_algebraicClosure_iff.1 q) fun b m e => n ⟨b, m, e⟩
    exact t (h σ fun c m k => by rw [pow_one]; exact s c k m)
  obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.1 m
  rw [eq_ratCast] at e
  have c : (b.den : ℂ) * b = b.num := by exact_mod_cast b.den_mul_eq_num
  obtain ⟨k, d⟩ : (p : ℤ) ∣ b.num := by_contra fun n => (valuation_int_eq_one_of_not_dvd_1 hp lt n).not_lt (c ▸ scaled_det_eq_of_mem_span (natCast_mem V _) (e ▸ l))
  have u := valuation_int_eq_one_of_not_dvd_1 hp lt (n := b.den) fun n => hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes b.reduced (Int.natCast_dvd.1 ⟨k, d⟩) (Int.natCast_dvd_natCast.1 n))
  rw [← V.valuation_le_one_iff, map_div₀, ← e, show V.valuation b = V.valuation b.num by rw [← c, map_mul, ← Int.cast_natCast, u, one_mul], d, ← map_div₀, Int.cast_mul,
    Int.cast_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hp.ne_zero), V.valuation_le_one_iff]
  exact intCast_mem V k

open InvariantOrthogonalityConditions in
theorem admissible_of_hypersurface_root : intermediate_field_valuation_bounds_1 := by
  intro K N _ is_compatible_lie_extension
  haveI : NumberField K := {}
  obtain ⟨S, f, h⟩ := exists_finite_exceptional_valuation_set K
  let n := InvariantOrthogonalityConditions.mk (N : K) (Nat.cast_ne_zero.2 is_compatible_lie_extension.ne')
  obtain ⟨T, t⟩ := (s_units_finite_and_rank (f.union (exists_monic_division_degree_bound n).support.finite_toSet)).1.1
  choose s e using fun x : ConvexEquivariantParametrization K => IsAlgClosed.exists_pow_nat_eq (u x).1 two_pos
  haveI := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := Set.range fun x : T => s x.1.1) (by
    rintro _ ⟨x, rfl⟩
    exact IsIntegral.of_pow two_pos (by rw [e]; exact (SiegelGeometry.ArithmeticMatrixTheory.is_algebraic_of_mem_1 K (u x.1.1).2).isIntegral))
  refine ⟨K ⊔ .adjoin ℚ (Set.range fun x : T => s x.1.1), inferInstance, fun b m k => ?_⟩
  generalize hL : K ⊔ IntermediateField.adjoin ℚ (Set.range fun x : T => s x.1.1) = L
  have l : K ≤ L := hL ▸ le_sup_left
  have a : ∀ x : U (S ∪ (exists_monic_division_degree_bound n).support)ᶜ, ∃ z ∈ L, z ^ 2 = u x.1 := fun x => by
    have : x ∈ Submodule.span ℤ (T : Set _) := t ▸ trivial
    induction this using Submodule.span_induction with
    | mem x m => exact ⟨_, (hL ▸ le_sup_right : _ ≤ L) (IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self (⟨x, m⟩ : T))), e _⟩
    | zero => exact ⟨1, one_mem _, one_pow 2⟩
    | add x y _ _ i j =>
      obtain ⟨z, a, i⟩ := i
      obtain ⟨w, b, j⟩ := j
      exact ⟨z * w, mul_mem a b, by rw [mul_pow, i, j]; rfl⟩
    | smul c x _ i =>
      obtain ⟨z, a, i⟩ := i
      exact ⟨z ^ c, zpow_mem a c, by rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, i]; simp [u]; exact (map_zpow₀ (algebraMap K ℂ) _ c).symm⟩
  obtain rfl | exi_122 := eq_or_ne b 0
  · exact zero_mem _
  let c := InvariantOrthogonalityConditions.mk (⟨_, m⟩ : K) fun z => pow_ne_zero 2 exi_122 (congrArg Subtype.val z)
  obtain ⟨x, g⟩ := h ((exists_monic_division_degree_bound c).mapRange (· / 2) rfl)
  obtain ⟨z, a, i⟩ := a ⟨c - 2 • x, fun v m => by
    obtain ⟨O, o⟩ := SiegelGeometry.ArithmeticMatrixTheory.exists_valuation_subring_comap (algebraMap K ℂ) (eigenvalue_valuation_eq_of_integral_left_mul v).valuationSubring
    have q : ∀ a b : K, eigenvalue_valuation_eq_of_integral_left_mul v a = eigenvalue_valuation_eq_of_integral_left_mul v b ↔ O.valuation a = O.valuation b := fun a b => by
      rw [le_antisymm_iff, (eigenvalue_valuation_eq_of_integral_left_mul v).isEquiv_valuation_valuationSubring, (eigenvalue_valuation_eq_of_integral_left_mul v).isEquiv_valuation_valuationSubring, ← le_antisymm_iff, ← o]
      exact SiegelGeometry.ArithmeticMatrixTheory.comap_valuation_eq_iff O _ a b
    obtain ⟨a, a1, a2⟩ := k O (by simpa using (q N 1).1 ((exists_finite_span_of_integral_generators (x := n)).1 (Finsupp.notMem_support_iff.1 fun z => m (.inr z)) |>.trans (map_one _).symm))
    let y := InvariantOrthogonalityConditions.mk (⟨a, a1⟩ : K) fun z => exi_122 (by simpa [show a = 0 from congrArg Subtype.val z] using a2)
    have : valuation_pow_degree_le_of_total_degree_le v c = valuation_pow_degree_le_of_total_degree_le v (2 • y) := valuation_exponent_eq_of_agree.2 (((q _ _).2 (by rw [character_nsmul]; simpa [c, y, u, InvariantOrthogonalityConditions.mk] using a2)).trans transfer_of_surjective_reindexing)
    rw [map_sub, map_nsmul, g v fun z => m (.inl z), Finsupp.mapRange_apply, division_bound_eq_valuation_exponent, this, map_nsmul]
    simp⟩
  have : b ^ 2 = (z * u x) ^ 2 := by
    rw [mul_pow, i, map_sub_eq_div_1, character_nsmul]
    exact congrArg Subtype.val (div_mul_cancel₀ (u c) (pow_ne_zero 2 (window_unit_ne_zero x))).symm
  obtain r | r := sq_eq_sq_iff_eq_or_eq_neg.1 this
  exacts [r ▸ mul_mem a (l (u x).2), r ▸ neg_mem (mul_mem a (l (u x).2))]

section
variable {W A : Type} [CommRing W] [CommRing A] {r : ℕ} {e e' : MvPowerSeries (Fin r) W →+* A} {t : A}
theorem exists_approx_of_decomposition_invariant (F : MvPowerSeries (Fin r) W) : ∃ G : Fin r → MvPowerSeries (Fin r) W, F = C (constantCoeff F) + ∑ c, X c * G c ∧
    ∀ c, constantCoeff (G c) = coeff (.single c 1) F := by
  have : ∀ a : Fin r →₀ ℕ, ∃ n : ℕ, a ≠ 0 → ∃ c : Fin r, n = c ∧ a c ≠ 0 := fun a => by
    by_cases h : a = 0
    · exact ⟨0, fun n => absurd h n⟩
    · obtain ⟨c, h⟩ := Finsupp.ne_iff.1 h
      exact ⟨c, fun _ => ⟨c, rfl, h⟩⟩
  choose k h using this
  obtain ⟨G, g⟩ : ∃ G : Fin r → MvPowerSeries (Fin r) W, ∀ c a, coeff a (G c) =
    if k (a + .single c 1) = c then coeff (a + .single c 1) F else 0 := ⟨fun c a => _, fun _ _ => rfl⟩
  refine ⟨G, MvPowerSeries.ext fun a => ?_, fun c => ?_⟩
  · simp only [map_add, map_sum, X_def, coeff_monomial_mul, coeff_C, g, one_mul, Finsupp.single_le_iff]
    obtain rfl | z := eq_or_ne a 0
    · simp
    obtain ⟨c, e, n⟩ := h a z
    rw [if_neg z, zero_add, Finset.sum_eq_single c (fun d _ m => ?_) (by simp), if_pos (Nat.one_le_iff_ne_zero.2 n),
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero n)), if_pos e]
    split_ifs with i j
    exacts [absurd (Fin.ext (by rw [← j, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 i), e])) m, rfl, rfl]
  · obtain ⟨d, e, n⟩ := h (.single c 1) (by simp)
    rw [← coeff_zero_eq_constantCoeff_apply, g, zero_add, if_pos (e.trans (congrArg _ (Finsupp.single_apply_ne_zero.1 n).1))]
def bounded_polynomial_projection (F : MvPowerSeries (Fin r) W) := (exists_approx_of_decomposition_invariant F).choose
theorem projective_incidence_locus (F : MvPowerSeries (Fin r) W) (c) : constantCoeff (bounded_polynomial_projection F c) = coeff (.single c 1) F := (exists_approx_of_decomposition_invariant F).choose_spec.2 c
theorem series_eval_eq_constant_add_sum (e : MvPowerSeries (Fin r) W →+* A) (F : MvPowerSeries (Fin r) W) :
    e F = e (C (constantCoeff F)) + ∑ c, e (X c) * e (bounded_polynomial_projection F c) :=
  (congrArg e (exists_approx_of_decomposition_invariant F).choose_spec.1).trans (by simp only [map_add, map_sum, map_mul, bounded_polynomial_projection])
theorem annihilate_creation_prod_of_vanish (x : ∀ b, t ∣ e (X b)) (F) : t ∣ e F - e (C (constantCoeff F)) := by
  rw [series_eval_eq_constant_add_sum e F, add_sub_cancel_left]; exact Finset.dvd_sum fun c _ => (x c).mul_right _
theorem symplectic_similitude_restriction {k : ℕ} (c : ∀ a, e (C a) = e' (C a)) (x : ∀ b, t ^ k ∣ e (X b) - e' (X b) ∧ t ∣ e' (X b)) :
    ∀ j ≤ k, ∀ F, t ^ j ∣ e F - e' F
  | 0, _, _ => by simp
  | j + 1, l, F => by
    rw [series_eval_eq_constant_add_sum e F, series_eval_eq_constant_add_sum e' F, c, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun b _ => ?_
    have := (((pow_dvd_pow t l).trans (x b).1).mul_right (e (bounded_polynomial_projection F b))).add
      (pow_succ' t j ▸ mul_dvd_mul (x b).2 (symplectic_similitude_restriction c x j (by omega) (bounded_polynomial_projection F b)))
    convert this using 1; ring
theorem ev (f : W →+* A) (x : Fin r → A) (n : ∀ b, IsNilpotent (x b)) :
    ∃ e : MvPowerSeries (Fin r) W →+* A, (∀ a, e (C a) = f a) ∧ ∀ b, e (X b) = x b := by
  letI := f.toAlgebra
  have h : HasSubst fun b => (C (x b) : MvPowerSeries Unit A) := hasSubst_of_constantCoeff_nilpotent (by simpa)
  exact ⟨constantCoeff.comp (substAlgHom h).toRingHom, fun a => congrArg constantCoeff ((substAlgHom h).commutes a),
    fun b => congrArg constantCoeff (substAlgHom_X h b)⟩
theorem nilpotent_matrix_lifting (f : W →+* A) {π : A} (z : IsNilpotent t) (sum_vanishes_iff_on_uniqueness_sets : t ∣ π) (pp : t ∣ p) (G : Fin r → Fin r → MvPowerSeries (Fin r) W)
    (U : Matrix (Fin r) (Fin r) A) (u : (of fun b c => f (constantCoeff (G b c))) * U = 1) (S₀ : Fin r → A)
    (h : ∀ b, t ∣ S₀ b ^ p - ∑ c, f (constantCoeff (G b c)) * S₀ c) : ∃ (e : MvPowerSeries (Fin r) W →+* A) (S : Fin r → A),
    (∀ a, e (C a) = f a) ∧ ∀ b, e (X b) = π * S b ∧ t ∣ S b - S₀ b ∧ S b ^ p = ∑ c, e (G b c) * S c := by
  choose e e1 e2 using fun S : Fin r → A => ev f (fun b => π * S b) fun b => by
    obtain ⟨y, rfl⟩ := sum_vanishes_iff_on_uniqueness_sets
    rw [mul_assoc]; exact (Commute.all _ _).isNilpotent_mul_right z
  have d : ∀ S F, t ∣ e S F - f (constantCoeff F) := fun S F => e1 S _ ▸ annihilate_creation_prod_of_vanish (fun b => e2 S b ▸ sum_vanishes_iff_on_uniqueness_sets.mul_right _) F
  have : ∀ k, ∃ S, ∀ b, t ∣ S b - S₀ b ∧ t ^ (k + 1) ∣ S b ^ p - ∑ c, e S (G b c) * S c := fun k => by
    induction k with
    | zero =>
      refine ⟨S₀, fun b => ⟨by simp, ?_⟩⟩
      convert (h b).sub (Finset.dvd_sum (s := .univ) fun c _ => (d S₀ (G b c)).mul_right (S₀ c)) using 1
      · simp
      · simp only [sub_mul, Finset.sum_sub_distrib]; ring
    | succ k i =>
      obtain ⟨S, i⟩ := i
      obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ : ∃ y : Fin r → A, (∀ b, t ^ (k + 1) ∣ y b) ∧ ∀ b, ∑ c, f (constantCoeff (G b c)) * y c =
          S b ^ p - ∑ c, e S (G b c) * S c := ⟨U *ᵥ fun b => S b ^ p - ∑ c, e S (G b c) * S c,
        fun b => by rw [mulVec, dotProduct]; exact Finset.dvd_sum fun c _ => (i c).2.mul_left (U b c), congrFun ((mulVec_mulVec _ _ _).trans (by rw [u, one_mulVec]))⟩
      have frame_residual : ∀ b, t ∣ S b + y b - S b := fun b => by simpa using (dvd_pow_self t k.succ_ne_zero).trans (mixed_anticommutator_eq_scaled_delta b)
      refine ⟨S + y, fun b => ⟨by convert (frame_residual b).add (i b).1 using 1; simp only [Pi.add_apply]; ring, ?_⟩⟩
      have a1 := mul_dvd_mul ((dvd_geom_sum₂_iff_of_dvd_sub (n := p) (frame_residual b)).2 (pp.mul_right _)) (mixed_anticommutator_eq_scaled_delta b)
      have a2 := Finset.dvd_sum (s := .univ) fun c _ => (mul_dvd_mul (d (S + y) (G b c)) (mixed_anticommutator_eq_scaled_delta c)).add
        ((pow_succ' t (k + 1) ▸ symplectic_similitude_restriction (e := e (S + y)) (e' := e S) (fun a => by rw [e1, e1]) (fun b => ⟨by
          rw [e2, e2, ← mul_sub, Pi.add_apply, add_sub_cancel_left, pow_succ']; exact mul_dvd_mul sum_vanishes_iff_on_uniqueness_sets (mixed_anticommutator_eq_scaled_delta b),
          e2 S b ▸ sum_vanishes_iff_on_uniqueness_sets.mul_right _⟩) _ le_rfl (G b c)).mul_right (S c))
      have a3 := geom_sum₂_mul (S b + y b) (S b) p
      rw [add_sub_cancel_left] at a3
      rw [pow_succ']
      convert a1.sub a2 using 1
      simp only [a3, sub_mul, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Pi.add_apply, y2]; ring
  obtain ⟨N, z⟩ := z
  obtain ⟨S, i⟩ := this N
  exact ⟨e S, S, e1 S, fun b => ⟨e2 S b, (i b).1, sub_eq_zero.1 (zero_dvd_iff.1 (by simpa [pow_succ, z] using (i b).2))⟩⟩
end

abbrev matrix_pair_compatible_1 (V : ValuationSubring ℂ) := V.comap (algebraMap Alg_100 ℂ)
def valuation_eval_hom_1 (V : ValuationSubring ℂ) : matrix_pair_compatible_1 V →+* ℂ := (algebraMap Alg_100 ℂ).comp (matrix_pair_compatible_1 V).subtype
theorem valuation_eval_injective : Function.Injective (valuation_eval_hom_1 V) := Subtype.val_injective.comp Subtype.val_injective
theorem local_section_valuation_estimate {σ : Type} {F : MvPowerSeries σ ℂ} : F ∈ (map (valuation_eval_hom_1 V)).range ↔ CompatibleRingLift V F ∧ ∀ a, coeff a F ∈ Alg_100 :=
  ⟨fun ⟨G, e⟩ => e ▸ ⟨fun a => (coeff a G).2, fun a => (coeff a G).1.2⟩, fun h => ⟨fun a => ⟨⟨_, h.2 a⟩, h.1 a⟩, rfl⟩⟩
theorem valuation_eval_le {a b : matrix_pair_compatible_1 V} : b ∣ a ↔ V.valuation (valuation_eval_hom_1 V a) ≤ V.valuation (valuation_eval_hom_1 V b) :=
  (exists_congr fun _ => by rw [mul_comm, eq_comm, Subtype.ext_iff]; rfl).trans
    (((matrix_pair_compatible_1 V).valuation_le_iff a b).symm.trans (SiegelGeometry.ArithmeticMatrixTheory.residue_finrank_bound_of_degree V _ _ _))
theorem vanishing_of_monomial_relations (R : Type) [CommRing R] [IsDomain R] : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (j : R →+* Ω),
    Function.Injective j ∧ #Ω ≤ max #R ℵ₀ :=
  ⟨AlgebraicClosure (FractionRing R), _, inferInstance, (algebraMap (FractionRing R) _).comp (algebraMap R _),
    (algebraMap (FractionRing R) _).injective.comp (IsFractionRing.injective R _), (Algebra.IsAlgebraic.cardinalMk_le_max (FractionRing R) _).trans
      (max_le_max (IsLocalization.cardinalMk_le (nonZeroDivisors R)) le_rfl)⟩
theorem exists_map_of_aeval_eq_zero_iff {B : Type} [CommRing B] (c : #B ≤ 𝔠) (f : matrix_pair_compatible_1 V →+* B) (i : Function.Injective f) : ∃ g : B →+* ℂ, ∀ a, g (f a) = valuation_eval_hom_1 V a := by
  obtain ⟨P, _, -, d⟩ := Ideal.exists_le_prime_disjoint ⊥ ((nonZeroDivisors (matrix_pair_compatible_1 V)).map f) (Set.disjoint_left.2 fun _ z ⟨a, m, e⟩ =>
    nonZeroDivisors.ne_zero m (i (e.trans (z.trans (map_zero f).symm))))
  obtain ⟨Ω, _, _, j₀, j, c'⟩ := vanishing_of_monomial_relations (MvPolynomial ℂ (B ⧸ P))
  let q := j₀.comp (MvPolynomial.C.comp (Ideal.Quotient.mk P))
  have k : Function.Injective (q.comp f) := (injective_iff_map_eq_zero _).2 fun a z => by_contra fun n => Set.disjoint_left.1 d
    (Ideal.Quotient.eq_zero_iff_mem.1 (MvPolynomial.C_eq_zero.1 (j (z.trans (map_zero _).symm)))) ⟨a, mem_nonZeroDivisors_of_ne_zero n, rfl⟩
  have := charZero_of_injective_ringHom k
  obtain ⟨ι⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (aleph0_lt_continuum.trans_eq mk_complex.symm) (Cardinal.eq.1
    ((mk_le_of_injective (j.comp MvPolynomial.X_injective)).antisymm (c'.trans
      (max_le (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le (mk_quotient_le.trans (c.trans_eq mk_complex.symm)) le_rfl)
        (aleph0_le_mk _))) (aleph0_le_mk _)))))
  obtain ⟨σ, s⟩ := algebraic_adjoin_of_dimension_gap Alg_100.toSubfield (SiegelGeometry.ArithmeticMatrixTheory.countable_algebraic_subfield _ fun a h => mem_algebraicClosure_iff.1 h)
    (ι.symm.toRingHom.comp (IsFractionRing.lift (K := Alg_100) k))
  exact ⟨(ι.symm.trans σ.symm).toRingHom.comp q, fun a => σ.symm_apply_eq.2
    ((s a.1).trans (congrArg ι.symm (IsFractionRing.lift_algebraMap k a))).symm⟩
theorem exists_ring_maps_with_nilpotent_images (hp : p.Prime) (lt : V.valuation p < 1) {t : matrix_pair_compatible_1 V} (t1 : V.valuation (valuation_eval_hom_1 V t) < 1) : ∃ (A : ℕ → Type) (_ : ∀ n, CommRing (A n))
    (f : ∀ n, matrix_pair_compatible_1 V →+* A n), (∀ n, IsNilpotent (f n t)) ∧ ∃ g : (∀ n, A n) →+* ℂ, ∀ a, g (Pi.ringHom f a) = valuation_eval_hom_1 V a := by
  let f n := Ideal.Quotient.mk (Ideal.span {t ^ n})
  have integral_matrix_hypotheses_of_growth : ∀ n, IsNilpotent (f n t) := fun n => ⟨n, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)⟩
  exact ⟨_, _, f, integral_matrix_hypotheses_of_growth, exists_map_of_aeval_eq_zero_iff (V := V) (B := ∀ n, _ ⧸ Ideal.span {t ^ n}) ((mk_le_of_surjective (f := fun (x : ℕ → matrix_pair_compatible_1 V) n => f n (x n))
    (Function.Surjective.piMap fun n => Ideal.Quotient.mk_surjective)).trans (by
      rw [← power_def, mk_nat, ← continuum_power_aleph0]; exact power_le_power_right ((mk_le_of_injective valuation_eval_injective).trans_eq mk_complex)))
    (Pi.ringHom f) ((injective_iff_map_eq_zero _).2 fun a k => by_contra fun n => by
      obtain ⟨m, i⟩ := embedding_norm_bound_of_galois_bounds hp V lt (mem_algebraicClosure_iff.1 a.1.2) (mem_algebraicClosure_iff.1 t.1.2)
        (fun z => n (Subtype.ext (Subtype.ext z))) t1
      have := valuation_eval_le.1 (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (congrFun k m)))
      rw [map_pow, map_pow] at this
      exact i.not_ge this)⟩
set_option maxHeartbeats 800000 in
theorem field_ring_property_of_local_comparison : arithmetic_valuation_condition_2 := by
  intro V p r π ψ S₀ O hp lt hπ hO h u
  obtain rfl : O = (map (valuation_eval_hom_1 V)).range := Subring.ext fun F => (hO F).trans local_section_valuation_estimate.symm
  choose ψ e using fun b => (h b).1
  obtain rfl := funext e
  obtain ⟨S₀, rfl⟩ : ∃ S : Fin r → matrix_pair_compatible_1 V, S₀ = fun b => valuation_eval_hom_1 V (S b) := ⟨fun b => ⟨⟨_, (h b).2.2.2.1⟩, (h b).2.2.1⟩, rfl⟩
  have p1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
  have l : V.valuation π < 1 := (pow_lt_one_iff_of_nonneg zero_le' p1).1 (by rwa [← map_pow, hπ, Valuation.map_neg])
  have h_loc_21154 : π ≠ 0 := by rintro rfl; simp [p1, hp.ne_zero] at hπ
  obtain ⟨π, rfl⟩ : ∃ w, π = valuation_eval_hom_1 V w := ⟨⟨⟨π, mem_algebraicClosure_iff.2 (.of_pow (Nat.pos_of_ne_zero p1)
    (hπ ▸ (isAlgebraic_nat p).neg))⟩, (V.valuation_le_one_iff π).1 l.le⟩, rfl⟩
  replace hπ : π ^ (p - 1) = -p := valuation_eval_injective (by simpa using hπ)
  have z : ∀ b, constantCoeff (ψ b) = 0 := fun b => valuation_eval_injective ((h b).2.1.trans (map_zero _).symm)
  let y : Option (Fin r) → matrix_pair_compatible_1 V := fun o => o.elim π fun b => S₀ b ^ p - ∑ c, coeff (.single c 1) (ψ b) * S₀ c
  obtain ⟨t, t1, t2⟩ : ∃ t, V.valuation (valuation_eval_hom_1 V t) < 1 ∧ ∀ o, t ∣ y o := by
    obtain ⟨o, m⟩ := Finite.exists_max fun o => V.valuation (valuation_eval_hom_1 V (y o))
    refine ⟨_, ?_, fun o => valuation_eval_le.2 (m o)⟩
    rcases o with _ | b
    exacts [l, by simpa [y] using (h b).2.2.2.2]
  obtain ⟨U, u⟩ := ((isUnit_iff_isUnit_det (of fun b c => coeff (.single c 1) (ψ b))).2 (isUnit_of_dvd_one (valuation_eval_le.2
    (by rw [RingHom.map_det, map_one, map_one]; exact u.ge)))).exists_right_inv
  obtain ⟨A, _, f, integral_matrix_hypotheses_of_growth, g, hg⟩ := exists_ring_maps_with_nilpotent_images hp lt t1
  choose E S e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff using fun n => nilpotent_matrix_lifting (p := p) (π := f n π) (f n) (integral_matrix_hypotheses_of_growth n) (map_dvd _ (t2 none))
    (by simpa [hπ] using map_dvd (f n) ((t2 none).trans (dvd_pow_self π p1))) (fun b => bounded_polynomial_projection (ψ b)) (U.map (f n))
    (by simp only [projective_incidence_locus]; exact (map_mul (f n).mapMatrix _ _).symm.trans ((congrArg _ u).trans (map_one _))) (fun b => f n (S₀ b))
    fun b => by simpa [y, projective_incidence_locus] using map_dvd (f n) (t2 (some b))
  have m768693 : Function.Injective (map (σ := Fin r) (valuation_eval_hom_1 V)) := fun F G h => MvPowerSeries.ext fun a => valuation_eval_injective (congrArg (coeff a) h)
  let q := RingEquiv.ofBijective (map (σ := Fin r) (valuation_eval_hom_1 V)).rangeRestrict ⟨fun F G h => m768693 (congrArg Subtype.val h),
    RingHom.rangeRestrict_surjective _⟩
  obtain ⟨ε, hε⟩ : ∃ ε : (map (valuation_eval_hom_1 V)).range →+* ℂ, ∀ F, ε (q F) = g fun n => E n F :=
    ⟨g.comp ((Pi.ringHom E).comp q.symm.toRingHom), fun F => congrArg (fun H => g fun n => E n H) (q.symm_apply_apply F)⟩
  refine ⟨ε, q.surjective.forall.2 fun F a k => ?_, q.surjective.forall₂.2 fun F G k => ?_, q.surjective.forall.2 fun F k => ?_⟩
  · obtain rfl : valuation_eval_hom_1 V (constantCoeff F) = a := congrArg constantCoeff k
    rw [hε, ← hg, m768693 (k.trans (map_C _ _).symm)]
    exact congrArg g (funext fun n => e1 n _)
  · have s : HasSubst fun b => X b ^ p + p • ψ b := hasSubst_of_constantCoeff_zero fun b => by simp [z, hp.ne_zero]
    obtain rfl : F = substAlgHom s G := m768693 (k.trans (by rw [coe_substAlgHom, map_subst s]; simp; rfl))
    refine (hε _).trans ((congrArg g (funext fun n => ?_)).trans (hg (constantCoeff G)))
    refine (series_eval_eq_constant_add_sum ((E n).comp (substAlgHom s).toRingHom) G).trans ?_
    refine (congrArg₂ _ ((congrArg (E n) ((substAlgHom s).commutes _)).trans (e1 n _)) (Finset.sum_eq_zero fun b _ =>
      mul_eq_zero_of_left ((congrArg (E n) (substAlgHom_X s b)).trans ?_) _)).trans (add_zero _)
    have : f n π ^ p = -p * f n π := by simpa [hπ] using congrArg (f n) (pow_sub_one_mul hp.ne_zero π).symm
    rw [map_add, map_pow, map_nsmul, series_eval_eq_constant_add_sum (E n) (ψ b), z, map_zero, map_zero, e2, mul_pow, this, finite_prime_condition_of_max_valuation_diff]
    simp only [e2, zero_add, nsmul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun c _ => by ring
  have : ∀ n, ∃ m, E n F = f n (constantCoeff F) + f n π * (f n (∑ c, coeff (.single c 1) F * S₀ c) + f n t * m) := fun n => by
    obtain ⟨m, i⟩ := Finset.dvd_sum (s := .univ) fun c _ => ((spe_100 n c).mul_right (E n (bounded_polynomial_projection F c))).add
      ((annihilate_creation_prod_of_vanish (fun b => e2 n b ▸ (map_dvd _ (t2 none)).mul_right _) (bounded_polynomial_projection F c)).mul_left (f n (S₀ c)))
    refine ⟨m, ?_⟩
    rw [← i, series_eval_eq_constant_add_sum (E n) F]
    simp only [e1, e2, map_sum, map_mul, projective_incidence_locus, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun c _ => by ring)
  choose m i using this
  have i : ε (q F) = _ := (hε F).trans (congrArg g (funext i : _ = Pi.ringHom f _ + Pi.ringHom f π * (Pi.ringHom f _ + Pi.ringHom f t * m)))
  simp only [map_add, map_mul g, hg] at i
  have a : (ε (q F) - valuation_eval_hom_1 V (constantCoeff F)) / valuation_eval_hom_1 V π - valuation_eval_hom_1 V (∑ c, coeff (.single c 1) F * S₀ c) = valuation_eval_hom_1 V t * g m := by
    rw [i, add_sub_cancel_left, mul_div_cancel_left₀ _ h_loc_21154, add_sub_cancel_left]
  have w : ∀ a, valuation_eval_hom_1 V a ∈ Alg_100 := fun a => a.1.2
  have b : valuation_eval_hom_1 V t * g m ∈ Alg_100 := a ▸ sub_mem (div_mem (sub_mem k (w _)) (w _)) (w _)
  simp only [map_sum, map_mul] at a
  refine (congrArg V.valuation a).trans_lt (by_contra fun n => ?_)
  let w : matrix_pair_compatible_1 V := ⟨⟨_, inv_mem b⟩, inv_mem' V n⟩
  have := ((Pi.isUnit_iff (x := 1 - Pi.ringHom f t * (m * Pi.ringHom f w))).2 fun n =>
    ((Commute.all _ _).isNilpotent_mul_right (integral_matrix_hypotheses_of_growth n)).isUnit_one_sub).map g
  rw [map_sub, map_mul, map_mul, hg, hg, map_one, ← mul_assoc] at this
  exact this.ne_zero (sub_eq_zero.2 (mul_inv_cancel₀ fun z => n (by simp [z])).symm)

end finite_scale_index.ValuationLinearAlgebra.N
