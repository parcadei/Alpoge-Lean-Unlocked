import P.ExistsResidueSpecialization_M06602

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.SelfAdjointLieProjection
open Filter PowerSeries Matrix Nat
variable {R S A n : Type} [CommRing R] [CommRing S] [CommRing A] [Fintype n] [DecidableEq n] {m p : ℕ} {η : R →+* S} {h : R}
  {t t' : Fin m → R} {I J : Ideal A} {x x' : R →+* A}

theorem exists_unique_adic_solution [IsAdicComplete I A] (G : (n → A) → n → A) {L : Matrix n n A} (hL : IsUnit L.det) (h0 : ∀ i, G 0 i ∈ I)
    (h : ∀ k u z, (∀ i, u i ∈ I) → (∀ i, z i ∈ I ^ (k + 1)) → ∀ i, (G (u + z) - G u - L *ᵥ z) i ∈ I ^ (k + 2)) :
    ∃! u, (∀ i, u i ∈ I) ∧ G u = 0 := by
  classical
  have a : ∀ v i, ((if ∀ i, v i ∈ I then G v else L *ᵥ v) - L *ᵥ v) i ∈ I := fun v i => by
    split_ifs with c
    · simpa [sub_right_comm _ (G 0 i)] using add_mem
        (Ideal.pow_le_self two_ne_zero (h 0 0 v (fun _ => zero_mem _) (by simpa using c) i)) (h0 i)
    · simp
  refine (existsUnique_congr fun u => ?_).1 (exists_lift_of_jacobian_ne_zero (I := I) (fun v => if ∀ i, v i ∈ I then G v else L *ᵥ v) hL fun k u z s i => ?_)
  · split_ifs with c
    · exact (and_iff_right c).symm
    · refine iff_of_false (fun e => c ?_) fun e => c e.1
      rw [← one_mulVec u, ← nonsing_inv_mul _ hL, ← mulVec_mulVec, e]; simp
  cases k with
  | zero =>
    rw [zero_add, pow_one]
    convert sub_mem (a (u + z) i) (a u i) using 1
    simp only [mulVec_add, Pi.sub_apply, Pi.add_apply]; ring
  | succ k =>
    have e : (∀ i, (u + z) i ∈ I) ↔ ∀ i, u i ∈ I := forall_congr' fun i =>
      I.add_mem_iff_left (Ideal.pow_le_self k.succ_ne_zero (s i))
    simp only [e]
    split_ifs with c
    · exact h k u z c s i
    · simp [mulVec_add]
theorem adic_complete_quotient_of_pow_le {N : ℕ} (l : I ^ N ≤ J) : IsAdicComplete (I.map (Ideal.Quotient.mk J)) (A ⧸ J) :=
  adic_complete_of_nilpotent ⟨N, by rw [← Ideal.map_pow]; exact (Ideal.map_eq_bot_iff_le_ker _).2 (by rwa [Ideal.mk_ker])⟩
section
variable (e : SplitInvariantFrame p t)
include e
theorem SplitInvariantFrame.is_integral_quotient_of_prime_tests (differential_lie_comparison_reindex : (p : A) ∈ I) {N : ℕ} (l : I ^ N ≤ J) (a : ∀ f, x' f - x f ∈ I) (b : ∀ i, x' (t i) - x (t i) ∈ J) (f : R) :
    x' f - x f ∈ J :=
  have := adic_complete_quotient_of_pow_le l
  Ideal.Quotient.eq.1 (DFunLike.congr_fun (e.ext (I := I.map (Ideal.Quotient.mk J)) (Ideal.mem_map_of_mem _ differential_lie_comparison_reindex)
    (x := (Ideal.Quotient.mk J).comp x) (x' := (Ideal.Quotient.mk J).comp x') (fun f => Ideal.mem_map_of_mem _ (a f))
    fun i => Ideal.Quotient.eq.2 (b i)) f)
theorem SplitInvariantFrame.alg_100 [Fact p.Prime] [IsDomain A] [CharP A p] (x : R →+* A) {Q : MvPolynomial (Fin m) ℤ}
    (q : Q.map (Int.castRingHom (ZMod p)) ≠ 0) : ¬ (p : R) ∣ MvPolynomial.aeval t Q := fun ⟨w, s⟩ => by
  have : CharP A⟦X⟧ p := CharP.of_ringHom_of_ne_zero C p (Fact.out (p := p.Prime)).ne_zero
  obtain ⟨N, c⟩ := nz (fun i => x (t i)) q
  obtain ⟨y, ⟨-, hy⟩, -⟩ := e A⟦X⟧ (.span {X}) inferInstance (by simp) (C.comp x) (fun i => C (x (t i)) + X ^ (N i + 1))
    fun i => by simp [Ideal.mem_span_singleton]
  have := congrArg y s
  rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, MvPolynomial.map_aeval] at this
  exact c (Eq.trans (MvPolynomial.eval₂Hom_congr (Subsingleton.elim _ _) (funext hy).symm rfl) this)
theorem SplitInvariantFrame.exists_column_choice_for_det_product [IsLocalRing A] [IsHausdorff (Ideal.span {(p : A)}) A] {s : Finset R}
    (g : ∀ r, ∃ z ∈ Subring.closure (s : Set R), (p : R) ∣ r - z) (a : ∀ f, ¬ IsUnit (x' f - x f)) (b : ∀ i, x' (t i) = x (t i)) :
    x' = x := by
  obtain ⟨D, hD⟩ : ∃ D : Ideal A, D = .span ((fun f => x' f - x f) '' s) := ⟨_, rfl⟩
  have differential_lie_comparison_reindex := Ideal.mem_span_singleton_self (p : A)
  have c : ∀ f, x' f - x f ∈ Ideal.span {(p : A)} ⊔ D := fun f => by
    obtain ⟨z, map_zeta_ratio_inv_action, w, determinant_product_equations_of_fintype⟩ := g f
    rw [eq_add_of_sub_eq determinant_product_equations_of_fintype, map_add, map_add, add_sub_add_comm, map_mul, map_mul, map_natCast, map_natCast, ← mul_sub]
    exact Submodule.add_mem_sup (Ideal.mul_mem_right _ _ differential_lie_comparison_reindex) (Ideal.Quotient.eq.1 (RingHom.eqOn_set_closure
      (f := (Ideal.Quotient.mk D).comp x') (g := (Ideal.Quotient.mk D).comp x)
      (fun r u => Ideal.Quotient.eq.2 (hD ▸ Ideal.subset_span ⟨r, u, rfl⟩)) map_zeta_ratio_inv_action))
  have d : D ≤ .span {(p : A)} := Submodule.le_of_le_smul_of_le_jacobson_bot (I := D)
    (hD ▸ Submodule.fg_span (s.finite_toSet.image _)) (hD.trans_le (Ideal.span_le.2 (Set.forall_mem_image.2 fun f _ =>
      IsLocalRing.maximalIdeal_le_jacobson _ (a f)))) (hD.trans_le (Ideal.span_le.2 (Set.forall_mem_image.2 fun f _ =>
      e.is_integral_quotient_of_prime_tests (Ideal.mem_sup_left differential_lie_comparison_reindex) (N := 2) (by
        rw [sq, Ideal.sup_mul, Ideal.mul_sup D]
        exact sup_le (le_sup_of_le_left Ideal.mul_le_left) (sup_le_sup Ideal.mul_le_right le_rfl)) c (by simp [b]) f)))
  exact RingHom.ext fun f => sub_eq_zero.1 (eq_zero_of_mem_all_ideal_powers (I := .span {(p : A)}) fun k =>
    e.is_integral_quotient_of_prime_tests differential_lie_comparison_reindex le_rfl (fun f => sup_le le_rfl d (c f)) (by simp [b]) f)
variable {d : Fin m → DualDerivationBasis R} (dt : ∀ i j, d i (t j) = if i = j then 1 else 0)
include dt
theorem SplitInvariantFrame.first (differential_lie_comparison_reindex : (p : A) ∈ I) {k : ℕ} (a : ∀ f, x' f - x f ∈ I) (b : ∀ i, x' (t i) - x (t i) ∈ I ^ k) (f : R) :
    x' f - x f - ∑ j, (x' (t j) - x (t j)) * x (d j f) ∈ I ^ (k + 1) := by
  have := adic_complete_quotient_of_pow_le (le_refl (I ^ (k + 1)))
  refine Ideal.Quotient.eq.1 ((e.value_direct_sum_ge_log_card (I := I.map (Ideal.Quotient.mk (I ^ (k + 1)))) (Ideal.mem_map_of_mem _ differential_lie_comparison_reindex)
    (x := (Ideal.Quotient.mk _).comp x) (δ := .mk' (fun f => Ideal.Quotient.mk _ (x' f - x f)) fun f g => by
      rw [map_add, map_add, add_sub_add_comm, map_add]) (fun f g => Ideal.Quotient.eq.2 ?_) dt f).trans (by simp))
  convert Ideal.mul_mem_mul (e.is_integral_quotient_of_prime_tests differential_lie_comparison_reindex le_rfl a b f) (a g) using 1
  · rw [_root_.pow_succ]
  · simp only [map_mul]; ring
theorem SplitInvariantFrame.homogeneous_relations_change_basis (u : IsUnit (of fun i j => d i (t' j)).det) : SplitInvariantFrame p t' := fun B _ I _ differential_lie_comparison_reindex x τ s => by
  have k := fun (v : Fin m → B) (c : ∀ i, v i ∈ I) => (e B I ‹_› differential_lie_comparison_reindex x (fun i => x (t i) + v i) (by simpa using c)).exists
  have : Nonempty (R →+* B) := ⟨x⟩
  choose! y mixed_anticommutator_eq_scaled_delta y2 using k
  obtain ⟨v, ⟨v1, v2⟩, v3⟩ := exists_unique_adic_solution (I := I) (fun v j => y v (t' j) - τ j) (L := ((of fun i j => d i (t' j)).map x)ᵀ)
    (by rw [det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact u.map x)
    (fun j => by simpa using sub_mem (mixed_anticommutator_eq_scaled_delta 0 (fun _ => zero_mem _) (t' j)) (s j)) fun k v z a b j => by
      have c : ∀ i, (v + z) i ∈ I := fun i => add_mem (a i) (Ideal.pow_le_self k.succ_ne_zero (b i))
      have o : ∀ i, y (v + z) (t i) - y v (t i) = z i := fun i => by simp [y2 _ a, y2 _ c]
      convert add_mem (e.first dt differential_lie_comparison_reindex (x := y v) (x' := y (v + z)) (fun f => by simpa using sub_mem (mixed_anticommutator_eq_scaled_delta _ c f) (mixed_anticommutator_eq_scaled_delta _ a f))
        (fun i => o i ▸ b i) (t' j)) (sum_mem fun i (_ : i ∈ Finset.univ) =>
          (_root_.pow_succ I (k + 1)).ge (Ideal.mul_mem_mul (b i) (mixed_anticommutator_eq_scaled_delta _ a (d i (t' j))))) using 1
      simp only [o, Pi.sub_apply, mulVec, dotProduct, transpose_apply, map_apply, of_apply, mul_comm (z _), sub_mul,
        Finset.sum_sub_distrib]
      ring
  refine ⟨y v, ⟨mixed_anticommutator_eq_scaled_delta v v1, fun j => sub_eq_zero.1 (congrFun v2 j)⟩, fun w ⟨tez_100, twm_100⟩ => ?_⟩
  have c := fun i => tez_100 (t i)
  have o : y (fun i => w (t i) - x (t i)) = w :=
    e.ext differential_lie_comparison_reindex (fun f => by simpa using sub_mem (mixed_anticommutator_eq_scaled_delta _ c f) (tez_100 f)) fun i => by simp [y2 _ c]
  rw [← v3 _ ⟨c, funext fun j => by simp [o, twm_100]⟩, o]
end
theorem quotient_is_noetherian_of_generators [Fact p.Prime] [IsDomain (R ⧸ Ideal.span {(p : R)})] {f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}}
    (gradient_eq_fderiv_sum : f.Etale) (exists_common_period_mod_ideal : ∀ i, f (.X i) = Ideal.Quotient.mk _ (t i)) : IsNoetherianRing (R ⧸ Ideal.span {(p : R)}) ∧
    IsIntegrallyClosed (R ⧸ Ideal.span {(p : R)}) ∧ (∃ s : Finset R, ∀ r, ∃ z ∈ Subring.closure (s : Set R), (p : R) ∣ r - z) ∧
    ∀ b, ¬ (p : R) ∣ b → ∃ Q : MvPolynomial (Fin m) ℤ, Q.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
      MvPolynomial.aeval t Q ∈ Ideal.span {b, (p : R)} := by
  algebraize [f]
  obtain ⟨a1, a2⟩ := algebraic_integrally_closed_of_etale (A := MvPolynomial (Fin m) (ZMod p)) (S := R ⧸ Ideal.span {(p : R)})
  refine ⟨Algebra.FiniteType.isNoetherianRing (MvPolynomial (Fin m) (ZMod p)) _, a2, ?_, fun b c => ?_⟩
  · obtain ⟨s, hs⟩ := (Algebra.FiniteType.trans (R := ℤ) (S := MvPolynomial (Fin m) (ZMod p)) (A := R ⧸ Ideal.span {(p : R)})
      inferInstance inferInstance).1
    obtain ⟨s', -, s1, s2⟩ := Set.exists_subset_image_finite_and (f := Ideal.Quotient.mk (Ideal.span {(p : R)})) (s := .univ)
      (p := fun u => Subring.closure u = ⊤) |>.1 ⟨s, fun z _ => by simpa using Ideal.Quotient.mk_surjective z, s.finite_toSet,
        eq_top_iff.2 fun z _ => Subring.closure_le.2 (Set.union_subset (by rintro _ ⟨z, rfl⟩; simp) Subring.subset_closure)
          (Algebra.mem_adjoin_iff.1 (hs.ge Algebra.mem_top))⟩
    refine ⟨s1.toFinset, fun r => ?_⟩
    obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := (RingHom.map_closure _ _).trans s2 |>.ge (Subring.mem_top (Ideal.Quotient.mk _ r))
    exact ⟨z, by simpa using map_zeta_ratio_inv_action, Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 determinant_product_equations_of_fintype.symm)⟩
  obtain ⟨Q, q0, w, e⟩ := (a1.1 (Ideal.Quotient.mk _ b)).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero (mt (Ideal.Quotient.eq_zero_iff_dvd _ _).1 c))
  obtain ⟨Q, rfl⟩ := MvPolynomial.map_surjective _ (ZMod.ringHom_surjective (Int.castRingHom (ZMod p))) Q
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨v, wed_100⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (Eq.trans (DFunLike.congr_fun (MvPolynomial.ringHom_ext'
    (f := (Ideal.Quotient.mk _).comp (MvPolynomial.aeval (R := ℤ) t : MvPolynomial (Fin m) ℤ →+* R))
    (g := f.comp (MvPolynomial.map (Int.castRingHom (ZMod p)))) (Subsingleton.elim _ _) fun i => by simp [exists_common_period_mod_ideal]) Q) e))
  exact ⟨Q, q0, Ideal.mem_span_pair.2 ⟨w, v, (eq_add_of_sub_eq' wed_100).symm ▸ by ring⟩⟩
theorem exists_ring_lift_of_saturation (u : IsUnit (η h)) (sat : ∀ r, (p : S) ∣ η r → (p : R) ∣ r) (den : ∀ s, ∃ (k : ℕ) (r : R), (p : S) ∣ η h ^ k * s - η r)
    (g : R ⧸ Ideal.span {(p : R)} →+* A) (u' : IsUnit (g (Ideal.Quotient.mk _ h))) :
    ∃ κ : S →+* A, ∀ r, κ (η r) = g (Ideal.Quotient.mk _ r) :=
  let _ := (Ideal.quotientMap _ η (span_prime_le_comap (p := p) η)).toAlgebra
  have := (quotient_map_injective_of_approximation u sat den).2
  ⟨(IsLocalization.Away.lift _ u').comp (Ideal.Quotient.mk (.span {(p : S)})), fun r =>
    IsLocalization.Away.lift_eq (S := S ⧸ Ideal.span {(p : S)}) _ u' (Ideal.Quotient.mk _ r)⟩
theorem mem_pp_iff {k : ℕ} {a : A} : a ∈ Ideal.span {(p : A)} ^ k ↔ (p : A) ^ k ∣ a := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
section
variable (hp : p.Prime) [IsAdicComplete (Ideal.span {(p : R)}) R]
include hp
theorem theta_law_of_regular_odd_prime (o : p ≠ 2) (r : IsRegular (p : R)) : ThetaTransformationLaw p R :=
  ⟨fun _ z => (nat_cast_eq_prime_pow_mul_unit hp (Ideal.mem_span_singleton_self (p : R)) z).elim fun w e => e ▸ (r.pow _).mul w.isRegular, hp.ne_zero,
    fun j => (deriv_eval_eq_sum_linear_coeff_mul_deriv hp (Ideal.mem_span_singleton_self (p : R)) o).elim fun q s => ⟨_, (s j).1⟩⟩
theorem coeff_mul_pow_mem (o : p ≠ 2) (F : InseparableResidueComparison S) (π : F.π = p) {v : S} {j : ℕ} (s : η h * v ∈ exists_invariant_of_bounded_degree p η (h * h) j) :
    ∀ k, F.exists_polynomial_eval_sum_det k * v ^ k ∈ exists_invariant_of_bounded_degree p η (h * h) j := fun k => by
  cases k with
  | zero => simp [InseparableResidueComparison.exists_polynomial_eval_sum_det]
  | succ k =>
    obtain ⟨q, hq⟩ := deriv_eval_eq_sum_linear_coeff_mul_deriv hp (Ideal.mem_span_singleton_self (p : R)) o
    obtain ⟨c, e⟩ := (hq k).2
    rw [InseparableResidueComparison.exists_polynomial_eval_sum_det, π, F.compressed_linear_combination (factorial_ne_zero _) ((F.hq k).trans (show _ = _ • η (q k) by
      rw [← map_nsmul, (hq k).1, map_pow, map_natCast, π])), e, map_mul, map_pow, map_natCast, ← mul_assoc, ← _root_.pow_succ',
      mul_right_comm]
    refine mul_mem (prime_pow_mem_of_unit_pow_mem ?_) (image_mem_invariant_subring c)
    rw [map_mul, ← sq (η h), ← pow_mul, ← pow_sub_mul_pow _ (show k + 1 ≤ 2 * ((k + 1) / 2 + 1) by omega), mul_assoc, ← mul_pow]
    exact mul_mem (pow_mem (image_mem_invariant_subring h) _) (pow_mem s _)
theorem odd_prime_matrix_lift (o : p ≠ 2) (P : Prime (p : R)) (F : InseparableResidueComparison S) (π : F.π = p) (l : ∀ k, ∀ z ∈ F.J k, (p : S) ^ k ∣ z) (c : PeriodGrowthBounds R n m)
    (ψ : R →+* R) {v : Fin m → S} (wed_100 : ∀ i, algebraic_valuation_subring p η (v i)) {G : Matrix n n S} (hG : ∀ i j, algebraic_valuation_subring p η (G i j)) (i j : n) :
    algebraic_valuation_subring p η ((c.Y F (c.lie_projection_bound_mono F (η.comp ψ) v) (-v) * G) i j) := by
  obtain ⟨h, h1, h2⟩ := exists_common_denominator_11 P (y := Sum.elim v fun a : n × n => G a.1 a.2) (Sum.forall.2 ⟨wed_100, fun _ => hG _ _⟩)
  refine ⟨h * h, fun d => (P.dvd_or_dvd d).elim h1 h1, fun k => ?_⟩
  have a := fun i => bounded_invariant_mono (dvd_mul_right h h) (h2 i k)
  have b : ∀ z ∈ F.J k, z ∈ exists_invariant_of_bounded_degree p η (h * h) k := fun z s => (l k z s).elim fun w e => e ▸ prime_pow_mul_mem_invariant
  rw [mul_apply, Finset.mul_sum]
  refine sum_mem fun r _ => ?_
  rw [mul_left_comm, map_mul, mul_assoc, c.matrix_eq_period_product]
  exact mul_mem (series_sum_mem F b (fun i => coeff_mul_pow_mem hp o F π (by simpa using neg_mem (a (.inl i)))) fun I =>
    series_sum_mem F b (fun i => coeff_mul_pow_mem hp o F π (a (.inl i))) fun _ => image_mem_invariant_subring _) (mul_mem (image_mem_invariant_subring h) (a (.inr (r, j))))
variable (g : IsRegular (p : S)) (sat : ∀ r, (p : S) ∣ η r → (p : R) ∣ r)
include g sat
theorem bounded_generated_family_transfer {k : ℕ} (z : k ≠ 0) {r : R} {Q : S} (e : η r = k • Q) : ∃ Q₀, r = k • Q₀ := by
  obtain ⟨w, s⟩ := nat_cast_eq_prime_pow_mul_unit hp (Ideal.mem_span_singleton_self (p : R)) z
  obtain ⟨c, rfl⟩ := mem_ideal_power_of_constant_mul_mem g sat (k.factorization p) r ⟨η w * Q, by
    rw [e, nsmul_eq_mul, ← map_natCast η k, s, map_mul, map_pow, map_natCast, mul_assoc]⟩
  exact ⟨w⁻¹.1 * c, by rw [nsmul_eq_mul, s, mul_assoc, w.mul_inv_cancel_left]⟩
omit hp in
theorem mem_of_tendsto_scaled_difference [IsHausdorff (Ideal.span {(p : S)}) S] {y : S} (a : ∀ k, ∃ r, (p : S) ^ k ∣ y - η r) : ∃ r, η r = y := by
  choose r hr using a
  obtain ⟨z, hz⟩ := IsPrecomplete.prec (I := .span {(p : R)}) inferInstance (f := r) fun {k l} s => SModEq.sub_mem.2 (by
    rw [smul_eq_mul, Ideal.mul_top, mem_pp_iff]
    exact mem_ideal_power_of_constant_mul_mem g sat _ _ (by simpa using dvd_sub ((pow_dvd_pow _ s).trans (hr l)) (hr k)))
  refine ⟨z, (sub_eq_zero.1 (eq_zero_of_mem_all_ideal_powers (I := .span {(p : S)}) fun k => mem_pp_iff.2 ?_)).symm⟩
  have := SModEq.sub_mem.1 (hz k)
  rw [smul_eq_mul, Ideal.mul_top, mem_pp_iff] at this
  simpa using dvd_add (hr k) (show (p : S) ^ k ∣ η (r k) - η z by simpa using map_dvd η this)
theorem exists_ring_hom_extension_of_integral_2 [IsHausdorff (Ideal.span {(p : S)}) S] [IsDomain (R ⧸ Ideal.span {(p : R)})] (P : Prime (p : R))
    (H1 : ∀ x : FractionRing (R ⧸ Ideal.span {(p : R)}), (∀ (P : Ideal (R ⧸ Ideal.span {(p : R)})) [P.IsPrime],
      IsDiscreteValuationRing (Localization.AtPrime P) → ∃ t ∉ P, t • x ∈ (1 : Submodule (R ⧸ Ideal.span {(p : R)}) _)) →
      x ∈ (1 : Submodule (R ⧸ Ideal.span {(p : R)}) _))
    (al : ∀ b, ¬ (p : R) ∣ b → ∃ Q : MvPolynomial (Fin m) ℤ, Q.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
      MvPolynomial.aeval t Q ∈ Ideal.span {b, (p : R)}) (h0 : ¬ (p : R) ∣ h) (u : IsUnit (η h))
    (den : ∀ s, ∃ (k : ℕ) (r : R), (p : S) ∣ η h ^ k * s - η r) {G : Matrix n n S} (option_equiv_left_rename_some : ∀ i j, algebraic_valuation_subring p η (G i j))
    (H : ∀ N : Fin m → ℕ, ∃ (τ : R →+* R⟦X⟧) (τ' : S →+* S⟦X⟧), (∀ f, τ' (η f) = (τ f).map η) ∧ (∀ f, coeff 0 (τ' f) = f) ∧
      (∀ i, τ (t i) = C (t i) + X ^ (N i + 1)) ∧ ∀ E, 0 < E → ∀ j r s,
        ∃ w : n → n → R, p ^ (32 * E + j / E) * coeff j (τ' (G r s)) = ∑ a, ∑ b, η (w a b) * G a b) (r s : n) :
    ∃ z, η z = G r s := mem_of_tendsto_scaled_difference g sat fun k => by
  induction k with
  | zero => simp
  | succ k ih =>
  obtain ⟨r₀, y, e⟩ := ih
  have := Fact.mk hp
  have z : ∀ r, ¬ (p : R) ∣ r → Ideal.Quotient.mk (.span {(p : R)}) r ≠ 0 := fun r => mt (Ideal.Quotient.eq_zero_iff_dvd _ _).1
  have : CharP (R ⧸ Ideal.span {(p : R)}) p := (CharP.charP_iff_prime_eq_zero hp).2 ((Ideal.Quotient.eq_zero_iff_dvd _ _).2 dvd_rfl)
  have i := IsFractionRing.injective (R ⧸ Ideal.span {(p : R)}) (FractionRing (R ⧸ Ideal.span {(p : R)}))
  obtain ⟨κ, transfer_of_algebraic_independent_images⟩ := exists_ring_lift_of_saturation u sat den _ ((map_ne_zero_iff _ i).2 (z h h0)).isUnit
  obtain ⟨h', h1, h2⟩ := exists_common_denominator_11 P (y := fun a : n × n => G a.1 a.2) fun _ => option_equiv_left_rename_some _ _
  obtain ⟨l, a, norm_bound_operator_action⟩ := den y
  obtain ⟨Q, q, normalized_inverse_data_of_eval⟩ := al _ (mt (P.dvd_of_dvd_pow (n := l)) h0)
  obtain ⟨c, hc⟩ := coordinate_pow_mem_of_homogeneous_system H1 _ κ transfer_of_algebraic_independent_images (map_pow η h l ▸ norm_bound_operator_action) q normalized_inverse_data_of_eval (z h' h1) fun N => by
    obtain ⟨τ, τ', t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := H N
    refine ⟨τ, τ', t1, t2 y, matrix_submodule_bound_combined, fun E inverse_matrix_relations => ⟨32 * E + k + 2, fun j => ?_⟩⟩
    obtain ⟨w, hw⟩ := integral_base_of_positive_level E inverse_matrix_relations j r s
    obtain ⟨a, b, o⟩ := exists_congruent_multiple_of_mem_invariant (show η h' * ∑ a, ∑ b, η (w a b) * G a b ∈ exists_invariant_of_bounded_degree p η h' (32 * E + j / E + k + 1) by
      simp only [Finset.mul_sum, mul_left_comm (η h')]
      exact sum_mem fun a _ => sum_mem fun b _ => mul_mem (image_mem_invariant_subring _) (h2 (a, b) _))
    rw [← hw, eq_add_of_sub_eq e, map_add, map_add, t1, coeff_map, map_mul, map_pow, map_natCast, ← map_natCast (C (R := S)),
      ← map_pow C, coeff_C_mul] at o
    rw [show 32 * E + k + 2 + j / E = 32 * E + j / E + k + 2 by ring]
    generalize 32 * E + j / E = d at o ⊢
    obtain ⟨a', ha⟩ := mem_ideal_power_of_constant_mul_mem g sat (d + k) (a - h' ^ (d + k + 2) * p ^ d * coeff j (τ r₀))
      ⟨η h' ^ (d + k + 2) * coeff j (τ' y) - p * b, by
        simp only [map_sub, map_mul, map_pow, map_natCast]; linear_combination -o⟩
    refine ⟨a', b, (g.pow (d + k)).1 ?_⟩
    have := congrArg η ha
    simp only [map_sub, map_mul, map_pow, map_natCast] at this ⊢
    linear_combination o + this
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨b, norm_bound_operator_action⟩ := norm_bound_operator_action
  obtain ⟨v, wed_100⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (i (a₁ := Ideal.Quotient.mk _ a)
    (a₂ := Ideal.Quotient.mk _ (h ^ l * c)) (by
      have := congrArg κ norm_bound_operator_action
      rw [map_sub, map_mul, map_mul, ← map_pow, transfer_of_algebraic_independent_images, transfer_of_algebraic_independent_images, ← hc, ← map_natCast η, transfer_of_algebraic_independent_images, map_natCast, CharP.cast_eq_zero (R ⧸ _), map_zero,
        zero_mul, sub_eq_zero] at this
      rw [← this, map_mul, map_mul])))
  obtain ⟨w, hw⟩ : (p : S) ∣ y - η c := (u.pow l).dvd_mul_left.1 ⟨b + η v, by
    have := congrArg η wed_100
    simp only [map_sub, map_mul, map_pow, map_natCast] at this
    linear_combination norm_bound_operator_action + this⟩
  exact ⟨r₀ + p ^ k * c, w, by simp only [map_add, map_mul, map_pow, map_natCast]; linear_combination e + p ^ k * hw⟩
end

end finite_scale_index.SelfAdjointLieProjection
