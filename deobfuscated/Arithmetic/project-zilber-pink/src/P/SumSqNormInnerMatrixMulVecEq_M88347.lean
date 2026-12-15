import P.ExistsFixedTripotentOfIdempotent_M96861

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.observable_filtration_of_binary_height_bound
open MvPolynomial IsLocalRing
open Finset hiding map map_map
open integral_matrix_polynomial_bound (PadicComplexValuation ScaledLaurentMonomialData PeriodIsogenyData)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} {v : PadicComplexValuation p} {y : complex_coordinate_condition D.n ℝ} {h : MvPolynomial (Fin (C.r 3)) v.V}

theorem exists_unit_evaluation : PeriodIsogenyData v C h y ↔ ∃ i, ∃ c : ScaledLaurentMonomialData v C i y, IsUnit (eval (fun j => ⟨_, c.2.2.1 j⟩) h) :=
  exists_congr fun i => exists_prop.symm.trans (exists_congr fun c => by
    rw [v.V.valuation_eq_one_iff, ← coe_aeval_eq_eval]
    exact (congrArg (v.V.valuation · = 1) (aeval_algebraMap_apply ℂ (fun j => (⟨_, c.2.2.1 j⟩ : v.V)) h)).to_iff)
theorem isogeny_data_of_residue_divisibility {h' : MvPolynomial (Fin (C.r 3)) v.V} (d : h.map (residue _) ∣ h'.map (residue _)) (u : PeriodIsogenyData v C h' y) : PeriodIsogenyData v C h y := by
  simp only [exists_unit_evaluation, ← residue_ne_zero_iff_isUnit, map_eval] at u ⊢
  exact u.imp fun _ u => u.imp fun _ u => ne_zero_of_dvd_ne_zero u (map_dvd _ d)
theorem isogeny_data_under_iterated_twist {σ : ℂ ≃+* ℂ} {σ' : v.V →+* v.V} (co : ∀ x, (σ' x : ℂ) = σ x) (z : σ (C.ζ 3) = C.ζ 3) (n : ℕ) (u : ∃ y, PeriodIsogenyData v C h y) :
    ∃ y, PeriodIsogenyData v C (h.map (σ' ^ n)) y := by
  induction n with
  | zero => exact (map_id h).symm ▸ u
  | succ n ih =>
    obtain ⟨y, u⟩ := ih
    obtain ⟨i, c, u⟩ := exists_unit_evaluation.1 u
    obtain ⟨a, b⟩ := C.ex 3 σ three_pos dvd_rfl z
    obtain ⟨y', w, m, t⟩ := a y c.1
    obtain ⟨-, X, s, s0, q⟩ := b _ _ _ m t
    have e : ∀ j, C.θ 3 y' j / C.θ 3 y' i = σ' ⟨_, c.2.2.1 j⟩ := fun j => by
      rw [co, map_div₀, q]; exact mul_div_mul_left _ _ s0
    refine ⟨y', exists_unit_evaluation.2 ⟨i, ⟨X, q ▸ mul_ne_zero s0 (σ.map_ne_zero_iff.2 c.2.1), fun j => e j ▸ (σ' _).2, c.2.2.2.imp fun T t =>
      ⟨t.1, fun j l => e j ▸ (v.V.valuation_eq_one_iff _).1 (((v.V.valuation_eq_one_iff _).2 (t.2 j l)).map σ')⟩⟩, ?_⟩⟩
    convert u.map σ' using 1
    rw [map_eval, map_map, pow_succ']
    exact congrArg (eval · _) (funext fun j => Subtype.ext (e j))
theorem sum_sq_norm_inner_matrix_mul_vec_eq {k ι : Type} [Field k] [Fact p.Prime] [CharP k p] (fin : ∀ x : k, ∃ e : ℕ, 0 < e ∧ x ^ p ^ e = x) (h : MvPolynomial ι k) :
    ∃ n, ∀ d, ∃ a : ℤ, a = (∏ i ∈ range (n + 1), h.map (frobenius k p ^ i)).coeff d := by
  choose e e0 he using fin
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 (prod_pos fun d (_ : d ∈ h.support) => e0 (h.coeff d))
  have q : h.map (frobenius k p ^ (n + 1)) = h.map (frobenius k p ^ 0) := MvPolynomial.ext _ _ fun d => by
    rw [coeff_map, coeff_map]
    by_cases l : d ∈ h.support
    · rw [RingHom.coe_pow]
      exact Function.IsPeriodicPt.trans_dvd ((iterate_frobenius _ _ _).trans (he _)) (hn ▸ dvd_prod_of_mem _ l)
    · rw [notMem_support_iff.1 l, map_zero, map_zero]
  refine ⟨n, fun d => (mem_bot_iff_intCast p _).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2
    ((coeff_map (frobenius k p) _ d).symm.trans (congrArg (fun P : MvPolynomial ι k => P.coeff d) ?_)))⟩
  rw [map_prod, prod_range_succ, prod_range_succ', ← q]
  simp only [map_map, pow_succ', RingHom.mul_def]
theorem comp_pow_of_semiconjugacy {R k : Type} [CommRing R] [CommRing k] {r : R →+* k} {σ : R →+* R} {F : k →+* k} (h : ∀ a, r (σ a) = F (r a)) (n : ℕ) :
    r.comp (σ ^ n) = (F ^ n).comp r := RingHom.ext fun a => by
  simpa only [RingHom.comp_apply, RingHom.coe_pow] using Function.Semiconj.iterate_right h n a
theorem homogeneous_span_bound_of_nullstellensatz {R ι : Type} [CommRing R] (σ : R →+* R) (h : MvPolynomial ι R) (n : ℕ) : ∏ i ∈ range (2 ^ (n + 1)), h.map (σ ^ i) =
    (∏ i ∈ range (2 ^ n), h.map (σ ^ i)) * (∏ i ∈ range (2 ^ n), h.map (σ ^ i)).map (σ ^ 2 ^ n) := by
  simp only [pow_succ, mul_two, prod_range_add, map_prod, map_map, pow_add σ, RingHom.mul_def]
theorem homogeneous_frobenius_lift {R k ι : Type} [CommRing R] [Field k] [Fact p.Prime] [CharP k p] {r : R →+* k} {σ : R →+* R}
    (fin : ∀ x : k, ∃ e : ℕ, 0 < e ∧ x ^ p ^ e = x) (fr : ∀ a, r (σ a) = r a ^ p) {h : MvPolynomial ι R} {j} (hk : h.IsHomogeneous j) :
    ∃ (n j' : ℕ) (h' : MvPolynomial ι ℤ), h'.IsHomogeneous j' ∧ h.map r ∣ (h'.map (Int.castRingHom R)).map r ∧
      (h'.map (Int.castRingHom R)).map r ∣ (∏ i ∈ range (2 ^ n), h.map (σ ^ i)).map r := by
  obtain ⟨n, ha⟩ := sum_sq_norm_inner_matrix_mul_vec_eq fin (h.map r)
  choose a ha using ha
  have d1 := prod_dvd_prod_of_subset _ _ (fun i => h.map (σ ^ i)) (range_mono (Nat.lt_two_pow_self (n := n + 1)).le)
  have d2 : h.map (σ ^ 0) ∣ ∏ i ∈ range (n + 1), h.map (σ ^ i) := dvd_prod_of_mem (fun i => h.map (σ ^ i)) (mem_range.2 n.succ_pos)
  rw [pow_zero, RingHom.one_def, map_id] at d2
  have hN := IsHomogeneous.prod (range (n + 1)) _ _ fun i _ => hk.map (σ ^ i)
  simp only [map_map, ← comp_pow_of_semiconjugacy (F := frobenius k p) fr] at ha
  simp only [← map_map, ← map_prod, coeff_map] at ha
  generalize ∏ i ∈ range (n + 1), h.map (σ ^ i) = N at d1 d2 hN ha
  have b : ((∑ d ∈ N.support, monomial d (a d)).map (Int.castRingHom R)).map r = N.map r := by
    conv_rhs => rw [as_sum N]
    simp only [map_sum, map_monomial, eq_intCast, map_intCast, ha]
  have c : (∑ d ∈ N.support, monomial d (a d)).IsHomogeneous (∑ _ ∈ range (n + 1), j) :=
    .sum _ _ _ fun d l => isWeightedHomogeneous_monomial _ _ _ (hN (mem_support_iff.1 l))
  refine ⟨n + 1, _, _, c, ?_⟩
  rw [b]
  exact ⟨map_dvd (map r) d2, map_dvd (map r) d1⟩
theorem coordinate_dependence (fin : ∀ (p : ℕ) [Fact p.Prime] (j : ℂ ≃+* ℂ_[p]) (V : ValuationSubring ℂ), (∀ x, x ∈ V ↔ ‖j x‖ ≤ 1) →
    ∀ x : ResidueField V, ∃ e : ℕ, 0 < e ∧ x ^ p ^ e = x) : polynomial_specialization_condition_7 := fun D C p v r m c σ cp f z exi_145 k h hk ex => by
  obtain ⟨u, ⟨hp, j, hj⟩, valuation_le_pow_of_mem_pow⟩ := cp
  obtain ⟨σ', co⟩ : ∃ σ' : v.V →+* v.V, ∀ x, (σ' x : ℂ) = σ x := ⟨(σ.toRingHom.comp v.V.subtype).codRestrict v.V fun a => by
    simpa using add_mem ((v.V.valuation_le_one_iff _).1 (f _ a.2).le) (pow_mem a.2 p), fun _ => rfl⟩
  have : CharP (ResidueField v.V) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (map_natCast (residue v.V) p ▸
    (residue_eq_zero_iff _).2 ((v.V.valuation_lt_one_iff _).2 v.lt))
  have hN : ∀ n, (∏ i ∈ range n, h.map (σ' ^ i)).IsHomogeneous (∑ _ ∈ range n, k) := fun n => .prod _ _ _ fun _ _ => hk.map _
  have w : ∀ {h}, (∃ y, PeriodIsogenyData v C h y) → ∃ y ∈ D.analytic_sequence_of_auxiliary_hypotheses ⊤ c, PeriodIsogenyData v C h y := Exists.imp fun y t => ⟨mem_top_neighborhood t.choose_spec.1.1 c, t⟩
  have t : ∀ n, ∃ y, PeriodIsogenyData v C (∏ i ∈ range (2 ^ n), h.map (σ' ^ i)) y := fun n => by
    induction n with
    | zero => rw [pow_zero, prod_range_one]; exact isogeny_data_under_iterated_twist co z 0 ex
    | succ n ih =>
      obtain ⟨_, α, -, -, -, -, q⟩ := exi_145 _ _ _ (hN _) ((hN _).map _) (w ih) (w (isogeny_data_under_iterated_twist co z (2 ^ n) ih))
      rw [homogeneous_span_bound_of_nullstellensatz]
      exact ⟨_, q⟩
  obtain ⟨n, k', h', a, b, b'⟩ := homogeneous_frobenius_lift (r := residue v.V) (σ := σ') (fin p j v.V fun x => by rw [← hj, valuation_le_pow_of_mem_pow]) (fun a => by
    rw [← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, v.V.valuation_lt_one_iff]
    simpa [co] using f _ a.2) hk
  exact ⟨k', h', a, (t n).imp fun y => isogeny_data_of_residue_divisibility b', fun y => isogeny_data_of_residue_divisibility b⟩

end finite_scale_index.observable_filtration_of_binary_height_bound
