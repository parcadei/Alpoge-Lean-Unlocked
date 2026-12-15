import Mathlib
import P.LiftResidueArray_M03519

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.observable_filtration_of_binary_height_bound
open Matrix finite_scale_index.integral_matrix_polynomial_bound

open IsLocalRing in
theorem mem_maximal_ideal_iff_norm_lt_one {p : ℕ} [Fact p.Prime] (j : ℂ ≃+* ℂ_[p]) (V : ValuationSubring ℂ)
    (hV : ∀ x, x ∈ V ↔ ‖j x‖ ≤ 1) (a : V) : a ∈ maximalIdeal V ↔ ‖j a‖ < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  have ha : ‖j a‖ ≤ 1 := (hV a).1 a.2
  constructor
  · intro hu
    by_contra hlt
    have h1 : ‖j a‖ = 1 := le_antisymm ha (not_lt.1 hlt)
    have ha0 : (a : ℂ) ≠ 0 := by
      intro h0; rw [h0, map_zero, norm_zero] at h1; exact zero_ne_one h1
    have hb : (a : ℂ)⁻¹ ∈ V := (hV _).2 (by rw [map_inv₀, norm_inv, h1, inv_one])
    exact hu (IsUnit.of_mul_eq_one ⟨_, hb⟩ (Subtype.ext (by simp [ha0])))
  · rintro hlt ⟨u, hu⟩
    have hb : ‖j ((u⁻¹ : Vˣ) : V)‖ ≤ 1 := (hV _).1 (u⁻¹ : Vˣ).1.2
    have hm : ((u : V) : ℂ) * ((u⁻¹ : Vˣ) : V) = 1 := by
      exact congrArg Subtype.val u.mul_inv
    have := congrArg (fun t => ‖j t‖) hm
    simp only [map_mul, norm_mul, map_one, norm_one] at this
    rw [hu] at this
    have h0 : 0 ≤ ‖j ((u⁻¹ : Vˣ) : V)‖ := norm_nonneg _
    nlinarith [norm_nonneg (j (a : ℂ))]

open IsLocalRing Polynomial in
theorem residue_monic_relation {p : ℕ} [hp : Fact p.Prime] (j : ℂ ≃+* ℂ_[p]) (V : ValuationSubring ℂ)
    (hV : ∀ x, x ∈ V ↔ ‖j x‖ ≤ 1) (z : V) : ∃ (d : ℕ) (a : ℕ → ℕ),
      residue V z ^ d + ∑ i ∈ Finset.range d, (a i : ResidueField V) * residue V z ^ i = 0 := by
  obtain ⟨w, hw⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt (j z) one_pos
  have hz : ‖j z‖ ≤ 1 := (hV z).1 z.2
  have hw1 : ‖(w : ℂ_[p])‖ ≤ 1 := by
    rw [dist_eq_norm] at hw
    have := IsUltrametricDist.norm_add_le_max (j z) ((w : ℂ_[p]) - j z)
    rw [add_sub_cancel, norm_sub_rev] at this
    exact this.trans (max_le hz hw.le)
  have h_lt_62 : ‖w‖ ≤ 1 := by rwa [← PadicComplex.norm_extends]
  set f := minpoly ℚ_[p] w with h_arg_5757
  have hint : IsIntegral ℚ_[p] w := Algebra.IsIntegral.isIntegral w
  have hf : f.Monic := minpoly.monic hint
  have intermediate_field_valuation_condition_holds_3 : spectralValue f = ‖w‖ := PadicAlgCl.spectralNorm_eq p w
  have h_loc_16179 : ∀ n, ‖f.coeff n‖ ≤ 1 := by
    intro n
    rcases lt_trichotomy n f.natDegree with h | h | h
    · have h1 := le_ciSup (spectralValueTerms_bddAbove f) n
      rw [spectralValueTerms_of_lt_natDegree f h] at h1
      change _ ≤ spectralValue f at h1
      rw [intermediate_field_valuation_condition_holds_3] at h1
      by_contra hc
      have hpos : (0 : ℝ) < 1 / ((f.natDegree : ℝ) - n) := by
        have : (n : ℝ) < f.natDegree := by exact_mod_cast h
        exact one_div_pos.2 (by linarith)
      have := Real.one_lt_rpow (not_le.1 hc) hpos
      linarith
    · rw [h, hf.coeff_natDegree, norm_one]
    · rw [coeff_eq_zero_of_natDegree_lt h, norm_zero]; exact zero_le_one
  set ι : ℚ_[p] →+* ℂ := (j.symm : ℂ_[p] →+* ℂ).comp (algebraMap ℚ_[p] ℂ_[p]) with hι
  have h_ne_zero_1269 : ∀ c, ‖j (ι c)‖ = ‖c‖ := by
    intro c; simp only [hι, RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
    exact norm_algebraMap' ℂ_[p] c
  set w' : ℂ := j.symm (w : ℂ_[p]) with hw'
  have h_mem_610 : w' ∈ V := (hV _).2 (by rw [hw', RingEquiv.apply_symm_apply]; exact hw1)
  have hzw : residue V z = residue V ⟨w', h_mem_610⟩ := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximal_ideal_iff_norm_lt_one j V hV]
    change ‖j ((z : ℂ) - w')‖ < 1
    rw [map_sub, hw', RingEquiv.apply_symm_apply, ← dist_eq_norm]; exact hw
  have h_mem_256 : ∀ n, ι (f.coeff n) ∈ V := fun n => (hV _).2 (by rw [h_ne_zero_1269]; exact h_loc_16179 n)
  have scaled_root_bound : ∑ i ∈ Finset.range (f.natDegree + 1), ι (f.coeff i) * w' ^ i = 0 := by
    have h0 := minpoly.aeval ℚ_[p] w
    have h1 := congrArg ((j.symm : ℂ_[p] →+* ℂ).comp (algebraMap (PadicAlgCl p) ℂ_[p])) h0
    rw [map_zero, aeval_def, hom_eval₂, eval₂_eq_sum_range] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
  have h_mem_820 : ∑ i ∈ Finset.range (f.natDegree + 1), (⟨ι (f.coeff i), h_mem_256 i⟩ : V) * ⟨w', h_mem_610⟩ ^ i = 0 := by
    apply Subtype.ext; simpa using scaled_root_bound
  have happ : ∀ n, ∃ a : ℕ, residue V ⟨ι (f.coeff n), h_mem_256 n⟩ = (a : ResidueField V) := by
    intro n
    let c' : ℤ_[p] := ⟨f.coeff n, h_loc_16179 n⟩
    obtain ⟨a, -, ha⟩ := PadicInt.exists_mem_range c'
    refine ⟨a, ?_⟩
    rw [← map_natCast (residue V), ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximal_ideal_iff_norm_lt_one j V hV]
    rw [mem_maximalIdeal, PadicInt.mem_nonunits] at ha
    change ‖j (ι (f.coeff n) - (a : ℂ))‖ < 1
    rw [← map_natCast ι a, ← map_sub, h_ne_zero_1269]
    have e : ((c' - a : ℤ_[p]) : ℚ_[p]) = f.coeff n - a := by
      rw [PadicInt.coe_sub, PadicInt.coe_natCast]
    rw [PadicInt.norm_def, e] at ha
    exact ha
  choose a ha using happ
  refine ⟨f.natDegree, a, ?_⟩
  have h2 := congrArg (residue V) h_mem_820
  rw [map_zero, map_sum, Finset.sum_range_succ] at h2
  simp only [map_mul, map_pow, ← hzw, ha] at h2
  rw [← h2, add_comm]
  congr 1
  have : residue V ⟨ι (f.coeff f.natDegree), h_mem_256 _⟩ = 1 := by
    rw [← map_one (residue V)]; congr 1; apply Subtype.ext; simp [hf.coeff_natDegree]
  rw [← ha, this, one_mul]

open IsLocalRing Polynomial in
theorem exists_frobenius_period {p : ℕ} [hp : Fact p.Prime] (j : ℂ ≃+* ℂ_[p]) (V : ValuationSubring ℂ)
    (hV : ∀ x, x ∈ V ↔ ‖j x‖ ≤ 1) (x : ResidueField V) : ∃ e : ℕ, 0 < e ∧ x ^ p ^ e = x := by
  have hp0 : ((p : ℕ) : ResidueField V) = 0 := by
    rw [← map_natCast (residue V), residue_eq_zero_iff, mem_maximal_ideal_iff_norm_lt_one j V hV]
    change ‖j (p : ℂ)‖ < 1
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have : CharP (ResidueField V) p := (CharP.charP_iff_prime_eq_zero hp.out).2 hp0
  letI : Algebra (ZMod p) (ResidueField V) := (ZMod.castHom dvd_rfl (ResidueField V)).toAlgebra
  obtain ⟨z, rfl⟩ := residue_surjective x
  obtain ⟨d, a, eventually_det_norm_controls_sum⟩ := residue_monic_relation j V hV z
  have exists_weighted_homogeneous_monic_relation : degree (∑ i : Fin d, C ((a i : ℕ) : ZMod p) * X ^ (i : ℕ)) < d :=
    degree_sum_fin_lt _
  have hint : IsIntegral (ZMod p) (residue V z) := by
    refine ⟨_, monic_X_pow_add exists_weighted_homogeneous_monic_relation, ?_⟩
    rw [eval₂_add, eval₂_X_pow, eval₂_finsetSum, ← eventually_det_norm_controls_sum]
    congr 1
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, map_natCast]
  set y := residue V z
  haveI := IntermediateField.adjoin.finiteDimensional hint
  haveI : Finite (IntermediateField.adjoin (ZMod p) {y}) := Module.finite_of_finite (ZMod p)
  letI : Fintype (IntermediateField.adjoin (ZMod p) {y}) := Fintype.ofFinite _
  have hcard := Module.card_eq_pow_finrank (K := ZMod p) (V := IntermediateField.adjoin (ZMod p) {y})
  rw [ZMod.card] at hcard
  refine ⟨Module.finrank (ZMod p) (IntermediateField.adjoin (ZMod p) {y}), Module.finrank_pos, ?_⟩
  have h1 := FiniteField.pow_card (⟨y, IntermediateField.mem_adjoin_simple_self (ZMod p) y⟩ :
    IntermediateField.adjoin (ZMod p) {y})
  rw [hcard] at h1
  exact congrArg Subtype.val h1


open IsLocalRing in
theorem char_p_residue_field {p : ℕ} [hp : Fact p.Prime] (j : ℂ ≃+* ℂ_[p]) (V : ValuationSubring ℂ)
    (hV : ∀ x, x ∈ V ↔ ‖j x‖ ≤ 1) : CharP (ResidueField V) p := by
  have hp0 : ((p : ℕ) : ResidueField V) = 0 := by
    rw [← map_natCast (residue V), residue_eq_zero_iff, mem_maximal_ideal_iff_norm_lt_one j V hV]
    change ‖j (p : ℂ)‖ < 1
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_p_lt_one
  exact (CharP.charP_iff_prime_eq_zero hp.out).2 hp0

open Polynomial in
theorem exists_nat_cast_of_frobenius_fixed {K : Type} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] (c : K) (hc : c ^ p = c) :
    ∃ n : ℕ, (n : K) = c := by
  classical
  by_contra eva_108
  simp only [not_exists] at eva_108
  have : ExpChar K p := ExpChar.prime hp.out
  have hP0 : (X ^ p - X : K[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hp.out.one_lt
  have exists_weighted_homogeneous_monic_relation : (X ^ p - X : K[X]).natDegree = p := FiniteField.X_pow_card_sub_X_natDegree_eq K hp.out.one_lt
  have hinj : Set.InjOn (fun n : ℕ => (n : K)) (Finset.range p : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < p := Finset.mem_range.1 ha
    have hb' : b < p := Finset.mem_range.1 hb
    have h1 := (CharP.natCast_eq_natCast K p).1 hab
    unfold Nat.ModEq at h1
    rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h1
  have hS : insert c ((Finset.range p).image (fun n : ℕ => (n : K))) ⊆ (X ^ p - X : K[X]).roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hc
    · obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hx
      have := map_natCast (frobenius K p) n
      rwa [frobenius_def] at this
  have hcard : (insert c ((Finset.range p).image (fun n : ℕ => (n : K)))).card = p + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn hinj, Finset.card_range]
    intro hmem
    obtain ⟨n, -, hn⟩ := Finset.mem_image.1 hmem
    exact eva_108 n hn
  have := (Finset.card_le_card hS).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
  omega

theorem frobenius_fixed_mul_period {K : Type} [CommRing K] {p e : ℕ} (x : K) (hx : x ^ p ^ e = x) (m : ℕ) :
    x ^ p ^ (e * m) = x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]

theorem exists_common_frobenius_period {K : Type} [CommRing K] {p : ℕ} (hx : ∀ x : K, ∃ e, 0 < e ∧ x ^ p ^ e = x)
    (s : Finset K) : ∃ e, 0 < e ∧ ∀ x ∈ s, x ^ p ^ e = x := by
  classical
  refine Finset.induction_on s ⟨1, one_pos, by simp⟩ ?_
  intro a s _ ih
  obtain ⟨e, he, hs⟩ := ih
  obtain ⟨f, hf, ha⟩ := hx a
  refine ⟨e * f, Nat.mul_pos he hf, fun x hx' => ?_⟩
  rcases Finset.mem_insert.1 hx' with rfl | hx'
  · rw [mul_comm]; exact frobenius_fixed_mul_period x ha e
  · exact frobenius_fixed_mul_period x (hs x hx') f

def iterate_ring_hom {A : Type} [CommRing A] (f : A →+* A) : ℕ → (A →+* A)
  | 0 => RingHom.id A
  | n + 1 => f.comp (iterate_ring_hom f n)

theorem iterate_ring_hom_comp {A : Type} [CommRing A] (f : A →+* A) (a b : ℕ) :
    (iterate_ring_hom f a).comp (iterate_ring_hom f b) = iterate_ring_hom f (a + b) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    show (f.comp (iterate_ring_hom f a)).comp (iterate_ring_hom f b) = f.comp (iterate_ring_hom f (a + b))
    rw [RingHom.comp_assoc, ih]

theorem comp_iterate_ring_hom {A B : Type} [CommRing A] [CommRing B] (f : A →+* A) (f' : B →+* B) (g : A →+* B)
    (h : g.comp f = f'.comp g) (n : ℕ) : g.comp (iterate_ring_hom f n) = (iterate_ring_hom f' n).comp g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show g.comp (f.comp (iterate_ring_hom f n)) = (f'.comp (iterate_ring_hom f' n)).comp g
    rw [← RingHom.comp_assoc, h, RingHom.comp_assoc, ih, RingHom.comp_assoc]

theorem iterate_frobenius_apply {K : Type} [CommRing K] (p : ℕ) [ExpChar K p] (n : ℕ) (x : K) :
    iterate_ring_hom (frobenius K p) n x = x ^ p ^ n := by
  induction n with
  | zero => simp [iterate_ring_hom]
  | succ n ih =>
    show frobenius K p (iterate_ring_hom (frobenius K p) n x) = _
    rw [ih, frobenius_def, ← pow_mul, pow_succ]

def polynomial_endomorphism_transform {A : Type} [CommRing A] {ι : Type} (f : A →+* A) (h : MvPolynomial ι A) (n : ℕ) :
    MvPolynomial ι A :=
  ∏ i ∈ Finset.range n, MvPolynomial.map (iterate_ring_hom f i) h

theorem polynomial_endomorphism_transform_add {A : Type} [CommRing A] {ι : Type} (f : A →+* A) (h : MvPolynomial ι A) (a b : ℕ) :
    polynomial_endomorphism_transform f h (a + b) = polynomial_endomorphism_transform f h a * MvPolynomial.map (iterate_ring_hom f a) (polynomial_endomorphism_transform f h b) := by
  unfold polynomial_endomorphism_transform
  rw [Finset.prod_range_add, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MvPolynomial.map_map, iterate_ring_hom_comp]

theorem polynomial_endomorphism_transform_one {A : Type} [CommRing A] {ι : Type} (f : A →+* A) (h : MvPolynomial ι A) :
    polynomial_endomorphism_transform f h 1 = h := by
  unfold polynomial_endomorphism_transform
  rw [Finset.prod_range_one]
  exact MvPolynomial.map_id h

theorem homogeneous_endomorphism_transform {A : Type} [CommRing A] {ι : Type} (f : A →+* A) (h : MvPolynomial ι A) {k : ℕ}
    (hh : h.IsHomogeneous k) (n : ℕ) : (polynomial_endomorphism_transform f h n).IsHomogeneous (n * k) := by
  have := MvPolynomial.IsHomogeneous.prod (Finset.range n) (fun i => MvPolynomial.map (iterate_ring_hom f i) h)
    (fun _ => k) (fun i _ => hh.map _)
  simpa [polynomial_endomorphism_transform] using this

theorem map_polynomial_endomorphism_transform {A B : Type} [CommRing A] [CommRing B] {ι : Type} (f : A →+* A) (f' : B →+* B)
    (g : A →+* B) (hc : g.comp f = f'.comp g) (h : MvPolynomial ι A) (n : ℕ) :
    MvPolynomial.map g (polynomial_endomorphism_transform f h n) = polynomial_endomorphism_transform f' (MvPolynomial.map g h) n := by
  unfold polynomial_endomorphism_transform
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MvPolynomial.map_map, MvPolynomial.map_map, comp_iterate_ring_hom f f' g hc]

theorem aeval_coe_eq_coe_eval {V : ValuationSubring ℂ} {n : ℕ} (x : Fin n → V) (g : MvPolynomial (Fin n) V) :
    MvPolynomial.aeval (fun j => (x j : ℂ)) g = ((MvPolynomial.eval x g : V) : ℂ) := by
  have := MvPolynomial.eval₂_comp_left (algebraMap V ℂ) (RingHom.id V) x g
  rw [RingHom.comp_id] at this
  rw [MvPolynomial.aeval_def]
  exact this.symm

theorem aeval_eq_coe_eval_subring {V : ValuationSubring ℂ} {n : ℕ} (a : Fin n → ℂ) (ha : ∀ l, a l ∈ V)
    (g : MvPolynomial (Fin n) V) :
    MvPolynomial.aeval a g = ((MvPolynomial.eval (fun l => (⟨a l, ha l⟩ : V)) g : V) : ℂ) :=
  aeval_coe_eq_coe_eval (fun l => (⟨a l, ha l⟩ : V)) g

theorem map_eval_mv_polynomial {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {n : ℕ} (x : Fin n → A)
    (g : MvPolynomial (Fin n) A) :
    f (MvPolynomial.eval x g) = MvPolynomial.eval (fun l => f (x l)) (MvPolynomial.map f g) := by
  rw [MvPolynomial.eval_map]
  have := MvPolynomial.eval₂_comp_left f (RingHom.id A) x g
  rw [RingHom.comp_id] at this
  exact this

theorem mem_auxiliary_sequence_top {D : IsHypersurfacePresentation} (c y : complex_coordinate_condition D.n ℝ) (hy : y ∈ D.X) : y ∈ D.analytic_sequence_of_auxiliary_hypotheses ⊤ c := by
  refine ⟨hy, ?_⟩
  show y - c ∈ Submodule.span ℝ (cartier_operator_of_perfect_field '' ((⊤ : RootCorootAxioms D.n) : Set (complex_coordinate_condition D.n ℚ)))
  rw [pi_eq_sum_univ (y - c)]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨fun j => if i = j then 1 else 0, Submodule.mem_top, ?_⟩)
  funext j
  simp only [cartier_operator_of_perfect_field]
  split_ifs <;> simp

section h_arg_13186
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} {v : PadicComplexValuation p}
open IsLocalRing

theorem eval_residue_ne_zero (g : MvPolynomial (Fin (C.r 3)) v.V) (y : complex_coordinate_condition D.n ℝ) :
    integral_matrix_polynomial_bound.PeriodIsogenyData v C g y ↔ ∃ i, ∃ hi : integral_matrix_polynomial_bound.ScaledLaurentMonomialData v C i y, MvPolynomial.eval (fun l => residue v.V ⟨_, hi.2.2.1 l⟩)
      (MvPolynomial.map (residue v.V) g) ≠ 0 := by
  constructor
  · rintro ⟨i, hi, wed_100⟩
    refine ⟨i, hi, ?_⟩
    have e1 : MvPolynomial.aeval (fun l => C.θ 3 y l / C.θ 3 y i) g =
        ((MvPolynomial.eval (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g : v.V) : ℂ) :=
      aeval_eq_coe_eval_subring (fun l => C.θ 3 y l / C.θ 3 y i) hi.2.2.1 g
    rw [e1, ← v.V.valuation_eq_one_iff] at wed_100
    rw [← map_eval_mv_polynomial (residue v.V) (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g, Ne, residue_eq_zero_iff,
      mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact wed_100
  · rintro ⟨i, hi, eva_108⟩
    refine ⟨i, hi, ?_⟩
    have e1 : MvPolynomial.aeval (fun l => C.θ 3 y l / C.θ 3 y i) g =
        ((MvPolynomial.eval (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g : v.V) : ℂ) :=
      aeval_eq_coe_eval_subring (fun l => C.θ 3 y l / C.θ 3 y i) hi.2.2.1 g
    rw [e1, ← v.V.valuation_eq_one_iff]
    rw [← map_eval_mv_polynomial (residue v.V) (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g, Ne, residue_eq_zero_iff,
      mem_maximalIdeal, mem_nonunits_iff, not_not] at eva_108
    exact eva_108

theorem period_isogeny_data_pair (g₁ g₂ : MvPolynomial (Fin (C.r 3)) v.V) (y : complex_coordinate_condition D.n ℝ) (h : integral_matrix_polynomial_bound.PeriodIsogenyData v C (g₁ * g₂) y) :
    integral_matrix_polynomial_bound.PeriodIsogenyData v C g₁ y ∧ integral_matrix_polynomial_bound.PeriodIsogenyData v C g₂ y := by
  obtain ⟨i, hi, eva_108⟩ := (eval_residue_ne_zero _ _).1 h
  rw [map_mul, map_mul] at eva_108
  exact ⟨(eval_residue_ne_zero _ _).2 ⟨i, hi, left_ne_zero_of_mul eva_108⟩, (eval_residue_ne_zero _ _).2 ⟨i, hi, right_ne_zero_of_mul eva_108⟩⟩

theorem period_isogeny_data_transfer {g₁ g₂ : MvPolynomial (Fin (C.r 3)) v.V}
    (hm : MvPolynomial.map (residue v.V) g₁ = MvPolynomial.map (residue v.V) g₂) (y : complex_coordinate_condition D.n ℝ)
    (h : integral_matrix_polynomial_bound.PeriodIsogenyData v C g₁ y) : integral_matrix_polynomial_bound.PeriodIsogenyData v C g₂ y := by
  rw [eval_residue_ne_zero] at h ⊢
  rw [← hm]
  exact h

theorem map_mem_of_coordinate_relation {σ : ℂ ≃+* ℂ} (hσ : v.theta_ratio_frobenius_congruence σ) {x : ℂ} (hx : x ∈ v.V) : σ x ∈ v.V := by
  have h1 : σ x - x ^ p ∈ v.V := v.V.mem_of_valuation_le_one _ (hσ x hx).le
  have h2 : x ^ p ∈ v.V := pow_mem hx p
  simpa using add_mem h1 h2

def coordinate_ring_endomorphism {σ : ℂ ≃+* ℂ} (hσ : v.theta_ratio_frobenius_congruence σ) : v.V →+* v.V where
  toFun x := ⟨σ x, map_mem_of_coordinate_relation hσ x.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

@[simp] theorem coe_valuation_automorphism {σ : ℂ ≃+* ℂ} (hσ : v.theta_ratio_frobenius_congruence σ) (x : v.V) : ((coordinate_ring_endomorphism hσ x : v.V) : ℂ) = σ x := rfl

theorem residue_automorphism_eq_frobenius {σ : ℂ ≃+* ℂ} (hσ : v.theta_ratio_frobenius_congruence σ) (x : v.V) :
    residue v.V (coordinate_ring_endomorphism hσ x) = residue v.V x ^ p := by
  rw [← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, v.V.valuation_lt_one_iff]
  have := hσ x x.2
  simpa using this

theorem period_isogeny_map {σ : ℂ ≃+* ℂ} (hσ : v.theta_ratio_frobenius_congruence σ) (hζ : σ (C.ζ 3) = C.ζ 3)
    (g : MvPolynomial (Fin (C.r 3)) v.V) (y : complex_coordinate_condition D.n ℝ) (hy : integral_matrix_polynomial_bound.PeriodIsogenyData v C g y) :
    ∃ y', integral_matrix_polynomial_bound.PeriodIsogenyData v C (MvPolynomial.map (coordinate_ring_endomorphism hσ) g) y' := by
  obtain ⟨i, hi, wed_100⟩ := hy
  have hex := C.ex 3 σ (by norm_num) (dvd_refl 3) hζ
  obtain ⟨y', u, hM, h_mem_990⟩ := hex.1 y hi.1
  obtain ⟨-, hy', s, hs, hθ⟩ := hex.2 y y' u hM h_mem_990
  have hr : ∀ l, C.θ 3 y' l / C.θ 3 y' i = σ (C.θ 3 y l / C.θ 3 y i) := by
    intro l
    rw [hθ, map_div₀]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_div_mul_left _ _ hs
  have hunit : ∀ z : v.V, v.V.valuation (z : ℂ) = 1 → v.V.valuation (σ z) = 1 := by
    intro z hz
    have hu : IsUnit z := (v.V.valuation_eq_one_iff z).2 hz
    have := (v.V.valuation_eq_one_iff (coordinate_ring_endomorphism hσ z)).1 (hu.map (coordinate_ring_endomorphism hσ))
    simpa using this
  refine ⟨y', i, ⟨hy', ?_, ?_, ?_⟩, ?_⟩
  · rw [hθ]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero hs ((map_ne_zero σ).2 hi.2.1)
  · intro l; rw [hr]; exact map_mem_of_coordinate_relation hσ (hi.2.2.1 l)
  · obtain ⟨T, hT, pol_110⟩ := hi.2.2.2
    refine ⟨T, hT, fun l hl => ?_⟩
    rw [hr]; exact hunit ⟨_, hi.2.2.1 l⟩ (pol_110 l hl)
  · have e1 : MvPolynomial.aeval (fun l => C.θ 3 y l / C.θ 3 y i) g =
        ((MvPolynomial.eval (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g : v.V) : ℂ) :=
      aeval_eq_coe_eval_subring (fun l => C.θ 3 y l / C.θ 3 y i) hi.2.2.1 g
    have e2 : MvPolynomial.aeval (fun l => C.θ 3 y' l / C.θ 3 y' i) (MvPolynomial.map (coordinate_ring_endomorphism hσ) g) =
        ((MvPolynomial.eval (fun l => coordinate_ring_endomorphism hσ (⟨_, hi.2.2.1 l⟩ : v.V))
          (MvPolynomial.map (coordinate_ring_endomorphism hσ) g) : v.V) : ℂ) := by
      have := aeval_coe_eq_coe_eval (fun l => coordinate_ring_endomorphism hσ (⟨_, hi.2.2.1 l⟩ : v.V)) (MvPolynomial.map (coordinate_ring_endomorphism hσ) g)
      have h_loc_24996 : (fun l => C.θ 3 y' l / C.θ 3 y' i) =
          fun l => ((coordinate_ring_endomorphism hσ (⟨_, hi.2.2.1 l⟩ : v.V) : v.V) : ℂ) := funext fun l => hr l
      rw [← this, h_loc_24996]
    rw [e2, ← map_eval_mv_polynomial (coordinate_ring_endomorphism hσ) (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g, coe_valuation_automorphism]
    rw [e1] at wed_100
    exact hunit _ wed_100

theorem period_isogeny_iterate {σ : ℂ ≃+* ℂ} (hσ : v.theta_ratio_frobenius_congruence σ) (hζ : σ (C.ζ 3) = C.ζ 3) (n : ℕ) :
    ∀ (g : MvPolynomial (Fin (C.r 3)) v.V) (y : complex_coordinate_condition D.n ℝ), integral_matrix_polynomial_bound.PeriodIsogenyData v C g y →
      ∃ y', integral_matrix_polynomial_bound.PeriodIsogenyData v C (MvPolynomial.map (iterate_ring_hom (coordinate_ring_endomorphism hσ) n) g) y' := by
  induction n with
  | zero =>
    intro g y hy
    refine ⟨y, ?_⟩
    show integral_matrix_polynomial_bound.PeriodIsogenyData v C (MvPolynomial.map (RingHom.id _) g) y
    rw [MvPolynomial.map_id]; exact hy
  | succ n ih =>
    intro g y hy
    obtain ⟨mixed_anticommutator_eq_scaled_delta, h1⟩ := ih g y hy
    obtain ⟨y2, h2⟩ := period_isogeny_map hσ hζ _ mixed_anticommutator_eq_scaled_delta h1
    refine ⟨y2, ?_⟩
    rw [MvPolynomial.map_map] at h2
    exact h2

theorem homogeneous_frobenius_transfer {r m : ℕ} {c : complex_coordinate_condition D.n ℝ} {σ : ℂ ≃+* ℂ} (hσ : v.theta_ratio_frobenius_congruence σ) (hζ : σ (C.ζ 3) = C.ζ 3)
    (hD : integral_matrix_polynomial_bound.point_set_condition v C r m c ⊤) {k : ℕ} (h : MvPolynomial (Fin (C.r 3)) v.V) (hh : h.IsHomogeneous k)
    (y₀ : complex_coordinate_condition D.n ℝ) (hy₀ : integral_matrix_polynomial_bound.PeriodIsogenyData v C h y₀) (j : ℕ) :
    ∃ y, integral_matrix_polynomial_bound.PeriodIsogenyData v C (polynomial_endomorphism_transform (coordinate_ring_endomorphism hσ) h (2 ^ j)) y := by
  induction j with
  | zero => exact ⟨y₀, by rw [pow_zero, polynomial_endomorphism_transform_one]; exact hy₀⟩
  | succ j ih =>
    obtain ⟨mixed_anticommutator_eq_scaled_delta, h1⟩ := ih
    obtain ⟨y2, h2⟩ := period_isogeny_iterate hσ hζ (2 ^ j) _ mixed_anticommutator_eq_scaled_delta h1
    have hk := homogeneous_endomorphism_transform (coordinate_ring_endomorphism hσ) h hh (2 ^ j)
    obtain ⟨ist_101, hi1, hu1⟩ := h1
    obtain ⟨ite_101, norm_inv_two_mul_i_le_one, hu2⟩ := h2
    obtain ⟨-, α, -, -, -, -, h3⟩ := hD (2 ^ j * k) _ _ hk (hk.map (iterate_ring_hom (coordinate_ring_endomorphism hσ) (2 ^ j)))
      ⟨mixed_anticommutator_eq_scaled_delta, mem_auxiliary_sequence_top c mixed_anticommutator_eq_scaled_delta hi1.1, ⟨ist_101, hi1, hu1⟩⟩ ⟨y2, mem_auxiliary_sequence_top c y2 norm_inv_two_mul_i_le_one.1, ⟨ite_101, norm_inv_two_mul_i_le_one, hu2⟩⟩
    rw [pow_succ, mul_two, polynomial_endomorphism_transform_add]
    exact ⟨_, h3⟩

end h_arg_13186

open IsLocalRing in
theorem polynomial_isogeny_criterion : polynomial_specialization_condition_7 := by
  rintro D C p v r m c σ hC hσ hζ hD k h hh ⟨y₀, hy₀⟩
  classical
  obtain ⟨u, ⟨h_le_5527, j, hj⟩, hu⟩ := hC
  have := h_le_5527
  have hV : ∀ x, x ∈ v.V ↔ ‖j x‖ ≤ 1 := fun x => (hu x).trans (by rw [hj])
  have : CharP (ResidueField v.V) p := char_p_residue_field j v.V hV
  have : ExpChar (ResidueField v.V) p := ExpChar.prime h_le_5527.out
  have hcomm : (residue v.V).comp (coordinate_ring_endomorphism hσ) = (frobenius (ResidueField v.V) p).comp (residue v.V) := by
    ext x
    rw [RingHom.comp_apply, RingHom.comp_apply, frobenius_def]
    exact residue_automorphism_eq_frobenius hσ x
  have analytic_polynomial_condition_of_special_linear : MvPolynomial.map (residue v.V) h ≠ 0 := by
    intro h0
    obtain ⟨i, hi, eva_108⟩ := (eval_residue_ne_zero h y₀).1 hy₀
    rw [h0, map_zero] at eva_108
    exact eva_108 rfl
  obtain ⟨e, he, uniform_points_of_dehomogenization⟩ := exists_common_frobenius_period (exists_frobenius_period j v.V hV)
    ((MvPolynomial.map (residue v.V) h).support.image fun d => (MvPolynomial.map (residue v.V) h).coeff d)
  have hfix : MvPolynomial.map (iterate_ring_hom (frobenius (ResidueField v.V) p) e) (MvPolynomial.map (residue v.V) h) =
      MvPolynomial.map (residue v.V) h := by
    ext d
    rw [MvPolynomial.coeff_map, iterate_frobenius_apply]
    by_cases hd : (MvPolynomial.map (residue v.V) h).coeff d = 0
    · rw [hd, zero_pow (pow_ne_zero _ h_le_5527.out.ne_zero)]
    · exact uniform_points_of_dehomogenization _ (Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.2 hd))
  have hQb : MvPolynomial.map (residue v.V) (polynomial_endomorphism_transform (coordinate_ring_endomorphism hσ) h e) =
      polynomial_endomorphism_transform (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) e :=
    map_polynomial_endomorphism_transform _ _ _ hcomm h e
  have h_loc_3372 : MvPolynomial.map (frobenius (ResidueField v.V) p)
      (polynomial_endomorphism_transform (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) e) =
      polynomial_endomorphism_transform (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) e := by
    have h1 : polynomial_endomorphism_transform (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) (e + 1) =
        (∏ i ∈ Finset.range e, MvPolynomial.map (iterate_ring_hom (frobenius (ResidueField v.V) p) (i + 1))
          (MvPolynomial.map (residue v.V) h)) *
        MvPolynomial.map (iterate_ring_hom (frobenius (ResidueField v.V) p) 0) (MvPolynomial.map (residue v.V) h) := by
      unfold polynomial_endomorphism_transform; exact Finset.prod_range_succ' _ _
    have h2 : polynomial_endomorphism_transform (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) (e + 1) =
        polynomial_endomorphism_transform (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) e *
        MvPolynomial.map (iterate_ring_hom (frobenius (ResidueField v.V) p) e) (MvPolynomial.map (residue v.V) h) := by
      unfold polynomial_endomorphism_transform; exact Finset.prod_range_succ _ _
    have h3 : MvPolynomial.map (frobenius (ResidueField v.V) p)
        (polynomial_endomorphism_transform (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) e) =
        ∏ i ∈ Finset.range e, MvPolynomial.map (iterate_ring_hom (frobenius (ResidueField v.V) p) (i + 1))
          (MvPolynomial.map (residue v.V) h) := by
      unfold polynomial_endomorphism_transform
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [MvPolynomial.map_map]
      rfl
    have h4 : MvPolynomial.map (iterate_ring_hom (frobenius (ResidueField v.V) p) 0) (MvPolynomial.map (residue v.V) h) =
        MvPolynomial.map (residue v.V) h := MvPolynomial.map_id _
    rw [h3]
    rw [h1, h4, hfix] at h2
    exact mul_right_cancel₀ analytic_polynomial_condition_of_special_linear h2
  have hfp : ∀ d, ∃ n : ℕ, (n : ResidueField v.V) =
      (MvPolynomial.map (residue v.V) (polynomial_endomorphism_transform (coordinate_ring_endomorphism hσ) h e)).coeff d := by
    intro d
    apply exists_nat_cast_of_frobenius_fixed
    have := congrArg (fun q => q.coeff d) h_loc_3372
    rw [MvPolynomial.coeff_map, frobenius_def] at this
    rw [hQb]
    exact this
  choose nn hnn using hfp
  obtain ⟨h', hh'⟩ : ∃ h' : MvPolynomial (Fin (C.r 3)) ℤ, h' =
      ∑ d ∈ (polynomial_endomorphism_transform (coordinate_ring_endomorphism hσ) h e).support, MvPolynomial.monomial d (nn d : ℤ) := ⟨_, rfl⟩
  have h_loc_16179 : ∀ d, h'.coeff d = if d ∈ (polynomial_endomorphism_transform (coordinate_ring_endomorphism hσ) h e).support then (nn d : ℤ) else 0 := by
    intro d
    rw [hh', MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    exact Finset.sum_ite_eq' _ _ _
  have h_loc_6632 := homogeneous_endomorphism_transform (coordinate_ring_endomorphism hσ) h hh e
  have h_le_473 : h'.IsHomogeneous (e * k) := by
    intro d hd
    rw [h_loc_16179] at hd
    split_ifs at hd with hm
    · exact h_loc_6632 (MvPolynomial.mem_support_iff.1 hm)
    · exact absurd rfl hd
  have h_loc_10644 : MvPolynomial.map (residue v.V) (h'.map (Int.castRingHom v.V)) =
      MvPolynomial.map (residue v.V) (polynomial_endomorphism_transform (coordinate_ring_endomorphism hσ) h e) := by
    ext d
    simp only [MvPolynomial.coeff_map]
    rw [h_loc_16179]
    split_ifs with hd
    · have := hnn d
      rw [MvPolynomial.coeff_map] at this
      rw [← this]
      simp
    · rw [MvPolynomial.notMem_support_iff.1 hd]
      simp
  obtain ⟨mixed_anticommutator_eq_scaled_delta, hy1⟩ := homogeneous_frobenius_transfer hσ hζ hD h hh y₀ hy₀ e
  have hle : e ≤ 2 ^ e := e.lt_two_pow_self.le
  rw [← Nat.add_sub_cancel' hle, polynomial_endomorphism_transform_add] at hy1
  have h_loc_3705 := (period_isogeny_data_pair _ _ _ hy1).1
  refine ⟨e * k, h', h_le_473, ⟨mixed_anticommutator_eq_scaled_delta, period_isogeny_data_transfer h_loc_10644.symm mixed_anticommutator_eq_scaled_delta h_loc_3705⟩, fun y hy => ?_⟩
  have hQ := period_isogeny_data_transfer h_loc_10644 y hy
  rw [← Nat.add_sub_cancel' (Nat.one_le_iff_ne_zero.2 he.ne'), polynomial_endomorphism_transform_add, polynomial_endomorphism_transform_one] at hQ
  exact (period_isogeny_data_pair _ _ _ hQ).1

end finite_scale_index.observable_filtration_of_binary_height_bound
