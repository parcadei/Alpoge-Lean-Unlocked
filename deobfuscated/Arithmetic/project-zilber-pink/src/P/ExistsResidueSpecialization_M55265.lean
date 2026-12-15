import P.ZeroFreePolydiscIffRingBifiltration_M29731
import P.DistLeOfRareResidueError_M21189
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.analytic_slice_decomposition
open MvPowerSeries RankedValueSpace RankedValueSpace.analytic_slice_decomposition
open Ideal (span mem_span_singleton)

variable {p m : ℕ} {R S T R' S' W : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing R'] [CommRing S'] [CommRing W]

variable (p) in
def ReductionCompatible (q : R →+* R') : Prop := Function.Surjective q ∧ ∀ x, q x = 0 ↔ (p : R) ∣ x
variable (p R) in
abbrev minpoly_eq_of_monic_irreducible : R →+* R ⧸ differential_lie_comparison_reindex p R := Ideal.Quotient.mk _
theorem minimal_polynomial_reduction_compatible : ReductionCompatible p (minpoly_eq_of_monic_irreducible p R) := ⟨Ideal.Quotient.mk_surjective, fun _ => Ideal.Quotient.eq_zero_iff_mem.trans mem_span_singleton⟩
theorem ReductionCompatible.map_sub_sum_zsmul {q : R →+* R'} (h : ReductionCompatible p q) : ∃ e : (R ⧸ differential_lie_comparison_reindex p R) ≃+* R', ∀ x, e (minpoly_eq_of_monic_irreducible p R x) = q x :=
  ⟨(Ideal.quotEquivOfEq (Ideal.ext fun x => mem_span_singleton.trans (h.2 x).symm)).trans
    (RingHom.quotientKerEquivOfSurjective h.1), fun _ => rfl⟩
theorem ReductionCompatible.eq {q : R →+* R'} (h : ReductionCompatible p q) {a b : R} : q a = q b ↔ (p : R) ∣ a - b := by rw [← h.2, map_sub, sub_eq_zero]
theorem ReductionCompatible.exists_bounded_local_ideal_expansion {q : R →+* R'} (h : ReductionCompatible p q) : (p : R') = 0 := by rw [← map_natCast q, h.2]
theorem ReductionCompatible.factorial_mem_prime_of_log_norm_bound {q : R →+* R'} (h : ReductionCompatible p q) (g : R →+* T) (h0 : (p : T) = 0) : ∃ g' : R' →+* T, g'.comp q = g :=
  ⟨_, q.liftOfSurjective_comp h.1 ⟨g, fun x hx => by
    obtain ⟨y, rfl⟩ := (h.2 x).1 hx
    rw [RingHom.mem_ker, map_mul, map_natCast, h0, zero_mul]⟩⟩
theorem ReductionCompatible.exists_etale_chart_auxiliary {q : R →+* R'} (h : ReductionCompatible p q) : ReductionCompatible p (MvPowerSeries.map (σ := Fin m) q) := by
  refine ⟨fun f => ?_, fun f => by simp only [nat_cast_dvd_iff_dvd_coeff, MvPowerSeries.ext_iff, coeff_map, map_zero, h.2]⟩
  choose u hu using fun d => h.1 (coeff d f)
  obtain ⟨g, hg⟩ := exists_power_series_with_coeff u
  exact ⟨g, MvPowerSeries.ext fun d => by rw [coeff_map, hg, hu]⟩
theorem ReductionCompatible.cont_diff_and_polynomial_of_linear_generators {σ : Type} {q : R →+* R'} (h : ReductionCompatible p q) : ReductionCompatible p (MvPolynomial.map (σ := σ) q) :=
  ⟨MvPolynomial.map_surjective q h.1, fun f => by
    simp only [← map_natCast (MvPolynomial.C : R →+* MvPolynomial σ R), MvPolynomial.C_dvd_iff_dvd_coeff, MvPolynomial.ext_iff,
      MvPolynomial.coeff_map, ← h.2]
    rfl⟩
theorem etale_mod_prime_iff {q : R →+* R'} {q' : S →+* S'} (h : ReductionCompatible p q) (h' : ReductionCompatible p q') {η : R →+* S} :
    ring_hom_condition_1 p η ↔ ∃ f : R' →+* S', f.Etale ∧ f.comp q = q'.comp η := by
  obtain ⟨e, he⟩ := h.map_sub_sum_zsmul
  obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := h'.map_sub_sum_zsmul
  have c := @RingHom.Etale.stableUnderComposition
  constructor <;> rintro ⟨f, a, b⟩
  · refine ⟨_, c _ e'.toRingHom (c e.symm.toRingHom f (.of_bijective e.symm.bijective) a) (.of_bijective e'.bijective),
      RingHom.ext fun x => ?_⟩
    show e' (f (e.symm (q x))) = q' (η x)
    rw [← he, e.symm_apply_apply, ← lie_bracket_eq_zero_of_ne]; exact congrArg e' (RingHom.congr_fun b x)
  · refine ⟨_, c _ e'.symm.toRingHom (c e.toRingHom f (.of_bijective e.bijective) a) (.of_bijective e'.symm.bijective),
      RingHom.ext fun x => ?_⟩
    show e'.symm (f (e (minpoly_eq_of_monic_irreducible p R x))) = minpoly_eq_of_monic_irreducible p S (η x)
    rw [he, RingEquiv.symm_apply_eq, lie_bracket_eq_zero_of_ne]; exact RingHom.congr_fun b x
theorem ring_hom_condition_comp {η : R →+* S} {ζ : S →+* T} (a : ring_hom_condition_1 p η) (b : ring_hom_condition_1 p ζ) : ring_hom_condition_1 p (ζ.comp η) :=
  let ⟨f, a, a'⟩ := a
  let ⟨g, b, b'⟩ := b
  ⟨g.comp f, RingHom.Etale.stableUnderComposition f g a b, by rw [RingHom.comp_assoc, a', ← RingHom.comp_assoc, b']; rfl⟩
theorem exists_compatible_ring_lift (el : polynomial_integrality_principle) (hp : p.Prime) {η : R →+* S} (a : comm_ring_condition p S) (b : ring_hom_condition_1 p η) (c : IsAdicComplete (differential_lie_comparison_reindex p T) T) {ρ : T →+* R'}
    (h : ReductionCompatible p ρ) (x : R →+* T) (y : S →+* R') (e : y.comp η = ρ.comp x) : ∃ y' : S →+* T, ρ.comp y' = y ∧ y'.comp η = x := by
  obtain ⟨u, hu⟩ := h.map_sub_sum_zsmul
  obtain ⟨y', ⟨h1, h2⟩, -⟩ := el p R S T η hp a b _ c (Ideal.mem_span_singleton_self _) x (u.symm.toRingHom.comp y)
    (RingHom.ext fun r => u.symm_apply_eq.2 ((RingHom.congr_fun e r).trans (hu _).symm))
  exact ⟨y', RingHom.ext fun s => (hu _).symm.trans (u.eq_symm_apply.1 (RingHom.congr_fun h1 s)), h2⟩

theorem mem_power_iff_dvd {k : ℕ} {x : R} : x ∈ differential_lie_comparison_reindex p R ^ k ↔ (p : R) ^ k ∣ x := by rw [Ideal.span_singleton_pow, mem_span_singleton]
theorem is_adic_complete_of_cauchy_limits {I : Ideal R} (h1 : ∀ x, (∀ k, x ∈ I ^ k) → x = 0)
    (h2 : ∀ f : ℕ → R, (∀ {m n}, m ≤ n → f m - f n ∈ I ^ m) → ∃ L, ∀ n, f n - L ∈ I ^ n) : IsAdicComplete I R where
  haus' x hx := h1 x (by simpa only [SModEq.zero, smul_eq_mul, Ideal.mul_top] using hx)
  prec' f hf := by
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hf ⊢
    exact h2 f hf
theorem adic_complete_of_prime_pow_eq_zero {i : ℕ} (h : (p : R) ^ i = 0) : IsAdicComplete (differential_lie_comparison_reindex p R) R :=
  is_adic_complete_of_cauchy_limits (fun x hx => by simpa [mem_power_iff_dvd, h] using hx i) fun f hf => ⟨f i, fun n => by
    rcases le_total n i with e | e
    · exact hf e
    · have := hf e
      rw [mem_power_iff_dvd, h, zero_dvd_iff, sub_eq_zero] at this
      simp [this]⟩
theorem abs_val_eq_one_of_valuation_eq_one (h : IsAdicComplete (differential_lie_comparison_reindex p R) R) {x y : R} (u : IsUnit x) (d : (p : R) ∣ x - y) : IsUnit y := by
  obtain ⟨v, wed_100⟩ := u.exists_right_inv
  have := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot (differential_lie_comparison_reindex p R) (mem_span_singleton.2 d)) (-v)
  exact isUnit_of_mul_isUnit_left (y := v) (by convert this using 1; linear_combination wed_100)
theorem exists_maximal_power_factor {π : R} {x : R} (h : ∃ n, ¬ π ^ n ∣ x) : ∃ a y, x = π ^ a * y ∧ ¬ π ∣ y := by
  obtain ⟨a, h1, h2⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun n => ¬ π ^ n ∣ x) (by simp) h
  obtain ⟨y, rfl⟩ := not_not.1 h1
  exact ⟨a, y, rfl, fun e => h2 (by rw [pow_succ]; exact mul_dvd_mul_left _ e)⟩
theorem mem_of_ramification_not_dvd (h : comm_ring_condition p R) {x : R} (x0 : x ≠ 0) : ∃ n, ¬ (p : R) ^ n ∣ x :=
  not_forall.1 fun e => x0 (eq_zero_of_forall_pow_dvd h.2 fun k => mem_power_iff_dvd.2 (e k))
theorem prime_not_dvd_mul (d : (differential_lie_comparison_reindex p R).IsPrime) {a b : R} (ha : ¬ (p : R) ∣ a) (hb : ¬ (p : R) ∣ b) : ¬ (p : R) ∣ a * b := fun e =>
  (d.mem_or_mem (mem_span_singleton.2 e)).elim (fun h => ha (mem_span_singleton.1 h)) fun h => hb (mem_span_singleton.1 h)
theorem prime_not_dvd_one (d : (differential_lie_comparison_reindex p R).IsPrime) : ¬ (p : R) ∣ 1 := fun e => d.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 e))
theorem prime_quotient_substitution_relations (h : comm_ring_condition p R) (d : (differential_lie_comparison_reindex p R).IsPrime) : IsDomain R := by
  haveI : Nontrivial R := nontrivial_of_ne 1 0 fun e => prime_not_dvd_one d (e ▸ dvd_zero _)
  haveI : NoZeroDivisors R := ⟨fun {a b} e => by
    by_contra! z
    obtain ⟨i, a, rfl, ha⟩ := exists_maximal_power_factor (mem_of_ramification_not_dvd h z.1)
    obtain ⟨j, b, rfl, hb⟩ := exists_maximal_power_factor (mem_of_ramification_not_dvd h z.2)
    rw [mul_mul_mul_comm, ← pow_add, (h.1.pow _).left.mul_left_eq_zero_iff] at e
    exact prime_not_dvd_mul d ha hb (e ▸ dvd_zero _)⟩
  exact NoZeroDivisors.to_isDomain R
theorem prime_pow_dvd_of_map_dvd {β : R →+* S} (s : IsSaturated_1 p β) (r : IsRegular (p : S)) (k : ℕ) {a : R} (h : (p : S) ^ k ∣ β a) : (p : R) ^ k ∣ a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    obtain ⟨a, rfl⟩ := s a ((dvd_pow_self _ k.succ_ne_zero).trans h)
    rw [map_mul, map_natCast, pow_succ', r.left.dvd_cancel_left] at h
    rw [pow_succ']; exact mul_dvd_mul_left _ (ih h)
theorem exists_residue_specialization (w : FourierJacobiConditions p W) : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (_ : CharP k p) (q : W →+* k), ReductionCompatible p q := by
  haveI := w.2.2.1
  letI := Ideal.Quotient.field (differential_lie_comparison_reindex p W)
  refine ⟨W ⧸ differential_lie_comparison_reindex p W, inferInstance, .of_exists_root _ fun f hf i => ?_, (CharP.charP_iff_prime_eq_zero w.1).2 minimal_polynomial_reduction_compatible.exists_bounded_local_ideal_expansion, _, minimal_polynomial_reduction_compatible⟩
  obtain ⟨g, rfl, e, hg⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (Polynomial.map_surjective (minpoly_eq_of_monic_irreducible p W) Ideal.Quotient.mk_surjective f) hf
  obtain ⟨a, ha⟩ := w.2.2.2 g hg (e ▸ Polynomial.degree_pos_of_irreducible i)
  exact ⟨minpoly_eq_of_monic_irreducible p W a, by rw [Polynomial.eval_map, Polynomial.eval₂_hom, minimal_polynomial_reduction_compatible.2]; exact ha⟩
theorem is_unit_of_not_prime_dvd (w : FourierJacobiConditions p W) {a : W} (h : ¬ (p : W) ∣ a) : IsUnit a := by
  obtain ⟨b, c, hc, e⟩ := w.2.2.1.exists_inv (mt mem_span_singleton.1 h)
  exact isUnit_of_mul_isUnit_right (abs_val_eq_one_of_valuation_eq_one w.2.1.2 isUnit_one (by rw [← e, add_sub_cancel_left]; exact mem_span_singleton.1 hc))

def ext (U : RingExtensionWithParameters p W m) (i : U.S →+* T) (a : comm_ring_condition p T) (b : ring_hom_condition_1 p i) : RingExtensionWithParameters p W m :=
  ⟨T, i.comp U.j, fun l => i (U.t l), a, by rw [← MvPolynomial.comp_eval₂Hom]; exact ring_hom_condition_comp U.exists_unique_adic_variable_lift b⟩
def wei_100 {ι : Type} [Finite ι] (V : ι → RingExtensionWithParameters p W m) : RingExtensionWithParameters p W m := ⟨∀ i, (V i).S, RingHom.pi fun i => (V i).j, fun l i => (V i).t l,
  ⟨(Commute.isRegular_iff (Commute.all _)).2 fun _ _ e => funext fun i => (V i).pad.1.left (congrFun e i),
    is_adic_complete_of_cauchy_limits (fun x hx => funext fun i => eq_zero_of_forall_pow_dvd (V i).pad.2 fun k => mem_power_iff_dvd.2 (pi_dvd_iff.1 (mem_power_iff_dvd.1 (hx k)) i)) fun f hf => by
      choose L hL using fun i => prec' (V i).pad.2 (fun n => f n i) fun e => mem_power_iff_dvd.2 (pi_dvd_iff.1 (mem_power_iff_dvd.1 (hf e)) i)
      exact ⟨L, fun n => mem_power_iff_dvd.2 (pi_dvd_iff.2 fun i => mem_power_iff_dvd.1 (hL i n))⟩⟩, by
  choose f a b using fun i => (V i).exists_unique_adic_variable_lift
  refine (etale_mod_prime_iff minimal_polynomial_reduction_compatible (q' := RingHom.pi fun i => (minpoly_eq_of_monic_irreducible p (V i).S).comp (Pi.evalRingHom _ i)) ⟨fun x => ?_, fun x => ?_⟩).2
    ⟨RingHom.pi f, ?_, RingHom.ext fun x => funext fun i => (RingHom.congr_fun (b i) x).trans (congrArg (minpoly_eq_of_monic_irreducible p _) ?_)⟩
  · choose y hy using fun i => Ideal.Quotient.mk_surjective (x i)
    exact ⟨y, funext hy⟩
  · exact funext_iff.trans ((forall_congr' fun i => minimal_polynomial_reduction_compatible.2 (x i)).trans pi_dvd_iff.symm)
  · letI := fun i => (f i).toAlgebra
    haveI := fun i => (a i).toAlgebra
    exact RingHom.etale_algebraMap.2 (inferInstance : Algebra.Etale (MvPolynomial (Fin m) W ⧸ differential_lie_comparison_reindex p _) (∀ i, (V i).S ⧸ differential_lie_comparison_reindex p _))
  · exact (MvPolynomial.map_eval₂Hom (RingHom.pi fun i => (V i).j) (fun l i => (V i).t l) (Pi.evalRingHom (fun i => (V i).S) i) x).symm⟩
theorem parabolic_automorphism_comp {U V V' : RingExtensionWithParameters p W m} {π π'} (a : SurjectiveParabolicLieEndomorphism U V π) (b : SurjectiveParabolicLieEndomorphism V V' π') : SurjectiveParabolicLieEndomorphism U V' (π'.comp π) :=
  ⟨by rw [RingHom.comp_assoc, a.1, b.1], fun i => by rw [RingHom.comp_apply, a.2, b.2]⟩

end finite_scale_index.period_coordinate_list.analytic_slice_decomposition
