import P.OrthogonalRelationExpansion_M41650
import P.ExistsAdjoinCoeffsOfValuationCover_M03054

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.has_prescribed_valuation_exponents
open Polynomial IntermediateField NumberField
open multivariate_polynomial_analytic_hypothesis (Pad_200 exists_monic_division_degree_bound)
open IntegralValuations_3 (val_166)
open Top (BoundedLieFiltration)
open Top.AbsoluteValueExtension

variable {k E : BoundedLieFiltration} {σ τ : InvariantTensorStabilizer} {p : ℕ} {v : Pad_200 p}
def exists_ring_realization_of_stabilizer (σ : InvariantTensorStabilizer) : ℂ →ₐ[ℚ] ℂ := (σ : ℂ →+* ℂ).toRatAlgHom
theorem polynomial_intertwine_of_linear (σ : InvariantTensorStabilizer) (a : ℂ) (f : ℚ[X]) : σ (aeval a f) = aeval (σ a) f := (aeval_algHom_apply (exists_ring_realization_of_stabilizer σ) a f).symm
theorem factorization_residue_coordinates {f : ℚ[X]} {a : ℂ} (σ : InvariantTensorStabilizer) (h : a ∈ f.rootSet ℂ) : σ a ∈ f.rootSet ℂ :=
  mem_rootSet.2 ⟨(mem_rootSet.1 h).1, by rw [← polynomial_intertwine_of_linear, (mem_rootSet.1 h).2, map_zero]⟩
def projection_sum_smul_eq_self (k : BoundedLieFiltration) : Subgroup InvariantTensorStabilizer where
  carrier := {σ | bou_100 k σ}
  mul_mem' {σ τ} h h' a m := (congrArg σ (h' a m)).trans (h a m)
  one_mem' _ _ := rfl
  inv_mem' {σ} h a m := σ.symm_apply_eq.2 (h a m).symm
theorem One.exists_base_coordinates_of_galois_stable_line (h : One v k) : bou_100 k v.σ := fun a m => sub_eq_zero.1 (v.ν.eq_zero.1 ((v.ν.nonneg _).eq_of_not_lt' fun l => by
  obtain ⟨q, e⟩ := h.2 a m _ l
  have := abs_sub_lt v.nonarchimedean_sum_le_one_mul (((v.fr _).1).trans_lt e) e
  rw [map_sub v.σ, map_ratCast, sub_sub_sub_cancel_right] at this
  exact this.false))
theorem One.mono (h : One v E) (l : k ≤ E) : One v k := ⟨h.1, fun a m => h.2 a (l m)⟩
theorem exists_independent_descent (E : BoundedLieFiltration) [FiniteDimensional ℚ E] : ∃ L : BoundedLieFiltration, E ≤ L ∧ FiniteDimensional ℚ L ∧ IsGalois ℚ L :=
  have : Normal ℚ (normalClosure ℚ E ℂ) :=
    (Algebra.IsAlgebraic.isNormalClosure_normalClosure (F := ℚ) (K := E) (L := ℂ) fun _ => IsAlgClosed.splits _).normal
  ⟨normalClosure ℚ E ℂ, le_normalClosure E, inferInstance, IsGalois.mk⟩
def exists_residue_specialization (L : BoundedLieFiltration) [Normal ℚ L] : InvariantTensorStabilizer →* Gal(L/ℚ) := (AlgEquiv.restrictNormalHom L).comp
  ⟨⟨fun σ => AlgEquiv.ofRingEquiv (f := σ) (exists_ring_realization_of_stabilizer σ).commutes, rfl⟩, fun _ _ => rfl⟩
theorem coe_residue_specialization (L : BoundedLieFiltration) [Normal ℚ L] (σ : InvariantTensorStabilizer) (a : L) : (exists_residue_specialization L σ a : ℂ) = σ a := AlgEquiv.restrictNormal_commutes _ L a
theorem specialization_eq_one_iff {L : BoundedLieFiltration} [Normal ℚ L] : exists_residue_specialization L σ = 1 ↔ bou_100 L σ :=
  ⟨fun h a m => (coe_residue_specialization L σ ⟨a, m⟩).symm.trans (by rw [h]; rfl), fun h => AlgEquiv.ext fun a => Subtype.ext
    ((coe_residue_specialization L σ a).trans (h _ a.2))⟩
theorem exists_uniform_stabilizer_power (E : BoundedLieFiltration) [FiniteDimensional ℚ E] : ∃ N, 0 < N ∧ ∀ σ : InvariantTensorStabilizer, bou_100 E (σ ^ N) := by
  obtain ⟨L, l, _, _⟩ := exists_independent_descent E
  exact ⟨Nat.card Gal(L/ℚ), Nat.card_pos, fun σ a m => specialization_eq_one_iff.1 (by rw [map_pow, pow_card_eq_one']) a (l m)⟩
theorem eve_101 {S : Finset ℂ} {n : ℕ} (c : S.card ≤ n) (h : ∀ a ∈ S, σ a ∈ S) {a : ℂ} (m : a ∈ S) : (σ ^ n.factorial) a = a := by
  have I : ∀ i : ℕ, (σ ^ i) a ∈ S := fun i => by
    induction i with
    | zero => exact m
    | succ i ih => rw [pow_succ']; exact h _ ih
  obtain ⟨i, hi, j, hj, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (n + 1)) (t := S)
    (by rw [Finset.card_range]; omega) (f := fun i => (σ ^ i) a) fun i _ => I i
  wlog l : i < j generalizing i j
  · exact this j hj i hi ne.symm e.symm (by omega)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt l
  obtain ⟨s, hs⟩ := Nat.dvd_factorial t.succ_pos (show t + 1 ≤ n by have := Finset.mem_range.1 hj; omega)
  rw [add_assoc, pow_add] at e
  rw [hs, pow_mul]
  exact pow_mem (S := MulAction.stabilizer InvariantTensorStabilizer a) ((σ ^ i).injective e).symm s
theorem valuation_aeval_le_height_pow (v : Pad_200 p) : v.ν p < 1 := v.hp.2 ▸ inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 v.hp.1.one_lt)
theorem valuation_eq_one_of_pow_eq_one_1 {ν : AbsoluteValue ℂ ℝ} {m : ℕ} (m0 : m ≠ 0) {x : ℂ} (h : x ^ m = 1) : ν x = 1 :=
  (pow_eq_one_iff_of_nonneg (ν.nonneg x) m0).1 (by rw [← map_pow, h, map_one])
theorem eq_of_pow_eq_of_valuation_sub_lt_one (v : Pad_200 p) {m : ℕ} (c : ¬ p ∣ m) {x y : ℂ} (h : x ^ m = y ^ m) (u : v.ν y = 1) (l : v.ν (x - y) < 1) : x = y := by
  have frame_residual : y ≠ 0 := v.ν.ne_zero_iff.1 (u.trans_ne one_ne_zero)
  refine (div_eq_one_iff_eq frame_residual).1 (by_contra fun ne => ?_)
  have e : (x / y) ^ m = 1 := by rw [div_pow, h, div_self (pow_ne_zero _ frame_residual)]
  replace l : v.ν (x / y - 1) < 1 := by rwa [div_sub_one frame_residual, map_div₀, u, div_one]
  generalize x / y = z at ne e l
  have I : ∀ i : ℕ, v.ν (z ^ i - 1) < 1 ∧ v.ν (∑ j ∈ Finset.range i, z ^ j - i) < 1 := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      refine ⟨?_, (congrArg v.ν (by rw [Finset.sum_range_succ]; push_cast; ring)).trans_lt (abs_add_lt v.nonarchimedean_sum_le_one_mul ih.2 ih.1)⟩
      rw [show z ^ (i + 1) - 1 = z * (z ^ i - 1) + (z - 1) by ring]
      exact abs_add_lt v.nonarchimedean_sum_le_one_mul (by rw [map_mul, valuation_eq_one_of_pow_eq_one_1 (m := m) (fun z => c (z ▸ dvd_zero p)) e, one_mul]; exact ih.1) l
  have := (I m).2
  rw [geom_sum_eq ne, e, sub_self, zero_div, zero_sub, v.ν.map_neg, ← Int.cast_natCast,
    exists_adjoin_coeffs_of_valuation_cover v.nonarchimedean_sum_le_one_mul v.hp.1 (valuation_aeval_le_height_pow v) (Int.natCast_dvd_natCast.not.2 c)] at this
  exact this.false
theorem frobenius_eq_pow_of_root_of_unity (v : Pad_200 p) {m q : ℕ} (c : ¬ p ∣ m) {z : ℂ} (h : z ^ m = 1) (l : v.ν z ≤ 1 → v.ν (τ z - z ^ q) < 1) : τ z = z ^ q :=
  have u : v.ν z = 1 := valuation_eq_one_of_pow_eq_one_1 (m := m) (fun z => c (z ▸ dvd_zero p)) h
  eq_of_pow_eq_of_valuation_sub_lt_one v c (by rw [← map_pow, pow_right_comm, h, map_one, one_pow]) (by rw [map_pow, u, one_pow]) (l u.le)
theorem automorphism_pow_apply_of_power {z : ℂ} {q : ℕ} (h : τ z = z ^ q) (i : ℕ) : (τ ^ i) z = z ^ q ^ i := by
  induction i with
  | zero => rw [pow_zero, pow_zero, pow_one]; rfl
  | succ i ih => rw [pow_succ', pow_succ', pow_mul, ← h, ← map_pow, ← ih]; rfl

theorem integral_height_estimate : integral_polynomial_condition_4 := fun ⟨_, ch⟩ height_data_reindex k E τ r _ l coordinate_bound_of_growth tendsto_inv_pow_at_top_zero => by
  obtain ⟨L, l', _, _⟩ := exists_independent_descent E
  have : NumberField L := {}
  let K := fixedField (Subgroup.zpowers (exists_residue_specialization L τ))
  let s : Gal(L/K) := fixingSubgroupEquiv K ⟨exists_residue_specialization L τ, (le_iff_le _ _).1 le_rfl (Subgroup.mem_zpowers _)⟩
  obtain ⟨p, Q, hp, d, m, n, f, -⟩ := ch K L s (r * (discr L).natAbs) (mul_pos tendsto_inv_pow_at_top_zero (Int.natAbs_pos.2 (discr_ne_zero L)))
  obtain ⟨v, c, e, -, a⟩ := height_data_reindex K L (algebraMap L ℂ) s p Q hp (fun z => d ((Int.natCast_dvd.1 z).mul_left r)) m n f
  refine ⟨p, v, fun z => d (z.mul_right _), ⟨c, fun b hb => a ⟨⟨b, l' (l hb)⟩, (mem_fixedField_iff _ _).2 ?_⟩⟩,
    fun b hb => (e ⟨b, l' hb⟩).trans (coe_residue_specialization L τ _)⟩
  rintro _ ⟨i, rfl⟩
  exact Subtype.ext (by simp only [← map_zpow]; exact (coe_residue_specialization L _ _).trans (zpow_mem (K := projection_sum_smul_eq_self k) coordinate_bound_of_growth i b hb))

theorem exists_polynomial_on_weight_spaces : field_valuation_bound := fun f F h => by
  classical
  let s := (f.rootSet_finite ℂ).toFinset
  have ev : ∀ a ∈ f.rootSet ℂ, (Lagrange.interpolate s id F).eval a = F a := fun a m =>
    Lagrange.eval_interpolate_at_node F (Set.injOn_id _) ((Set.Finite.mem_toFinset _).2 m)
  have d := Lagrange.degree_interpolate_lt (s := s) F (Set.injOn_id _)
  generalize Lagrange.interpolate s id F = P at ev d
  obtain ⟨P, rfl⟩ := (mem_lifts (f := algebraMap ℚ ℂ) P).1 ((lifts_iff_coeff_lifts P).2 fun i => mem_bot.1 (orthogonal_relation_expansion ⊥ fun σ _ => by
    have : P.map (σ : ℂ →+* ℂ) = P := eq_of_degrees_lt_of_eval_finset_eq s (degree_map_le.trans_lt d) d fun a m => by
      obtain ⟨a, rfl⟩ := σ.surjective a
      replace m := (Set.Finite.mem_toFinset _).1 m
      have m' := σ.symm_apply_apply a ▸ factorization_residue_coordinates σ.symm m
      rw [ev _ m, ← h σ a m', ← ev a m']
      exact eval_map_apply (σ : ℂ →+* ℂ) a
    exact (coeff_map (σ : ℂ →+* ℂ) i).symm.trans (congrArg (coeff · i) this)))
  exact ⟨P, fun a m => (eval_map_algebraMap P a).symm.trans (ev a m)⟩

theorem integral_polynomial_condition_19 : integral_polynomial_condition_61 := fun abs_charpoly_coeff_le k c N _ c0 is_compatible_lie_extension => by
  have pl : ∀ r, ∃ (p : ℕ) (v : Pad_200 p), 0 < r → ¬ p ∣ r ∧ One v k := fun r => by
    obtain ⟨p, v, a, b, -⟩ := abs_charpoly_coeff_le k k 1 (max r 1) ‹_› le_rfl (fun _ _ => rfl) (by omega)
    exact ⟨p, v, fun z => ⟨by rwa [max_eq_left z] at a, b⟩⟩
  choose q w hq using pl
  have q0 := fun r => (w r).hp.1.pos
  have d0 : ∀ p, 1 < p → 0 < c * exists_monic_division_degree_bound c p := fun p h => mul_pos c0 (mul_pos (by positivity) (Finset.prod_pos fun i m =>
    pow_pos (Nat.sub_pos_of_lt (Nat.one_lt_pow (by have := (Finset.mem_Icc.1 m).1; omega) h)) _))
  let B := fun p => p ^ c.factorial - 1
  let T := fun r => B (q r ^ (c * exists_monic_division_degree_bound c (q r)))
  have adjoint_relation_of_local_coordinates : ∀ r, 0 < T r := fun r => Nat.sub_pos_of_lt (Nat.one_lt_pow c.factorial_ne_zero
    (Nat.one_lt_pow (d0 _ (w r).hp.1.one_lt).ne' (w r).hp.1.one_lt))
  refine ⟨c * c * (T N * T (N * q N) * T (N * q N * q (N * q N))) ^ (c * c),
    mul_pos (mul_pos c0 c0) (pow_pos (mul_pos (mul_pos (adjoint_relation_of_local_coordinates _) (adjoint_relation_of_local_coordinates _)) (adjoint_relation_of_local_coordinates _)) _), fun l G E hl _ hE nm H σ hσ => ?_⟩
  obtain ⟨n, n0, hn⟩ := exists_uniform_stabilizer_power E
  let G' : Subgroup (projection_sum_smul_eq_self k) := ⟨G.comap (projection_sum_smul_eq_self k).subtype, fun {x} m => by
    have := mul_mem (pow_mem (show x.1 ∈ G from m) (n - 1)) (hE _ ((projection_sum_smul_eq_self E).inv_mem (hn x.1)))
    rwa [← pow_sub_one_mul n0.ne', mul_inv_rev, ← mul_assoc, ((Commute.refl _).pow_left _).inv_right, mul_inv_cancel_right] at this⟩
  have : G'.Normal := ⟨fun x m y => nm _ y.2 _ m⟩
  let π := QuotientGroup.mk' G'
  have hπ : ∀ x, π x = 1 ↔ x.1 ∈ G := fun x => QuotientGroup.eq_one_iff x
  refine (hπ (⟨σ, hσ⟩ ^ _)).1 ((map_pow π _ _).trans (orderOf_dvd_iff_pow_eq_one.1 ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
    fun r a hr ha => ?_)))
  obtain ⟨t, t1, t2, matrix_submodule_bound_combined⟩ : ∃ t, ¬ q t ∣ N * l * r ∧ One (w t) k ∧ T t ∣ T N * T (N * q N) * T (N * q N * q (N * q N)) := by
    have h1 := hq N is_compatible_lie_extension
    have h2 := hq _ (mul_pos is_compatible_lie_extension (q0 N))
    have h3 := hq _ (mul_pos (mul_pos is_compatible_lie_extension (q0 N)) (q0 (N * q N)))
    by_contra! z
    have y : ∀ t, ¬ q t ∣ N → q t ∣ N * l * r → q t = l ∨ q t = r := fun t a b =>
      (((w t).hp.1.dvd_mul.1 b).imp_left fun b => ((w t).hp.1.dvd_mul.1 b).resolve_left a).imp
        (Nat.prime_dvd_prime_iff_eq (w t).hp.1 hl).1 (Nat.prime_dvd_prime_iff_eq (w t).hp.1 hr).1
    have mixed_anticommutator_eq_scaled_delta := y _ h1.1 (by_contra fun x => z _ x h1.2 ((dvd_mul_right _ _).mul_right _))
    have y2 := y _ (fun x => h2.1 (x.mul_right _)) (by_contra fun x => z _ x h2.2 ((dvd_mul_left _ _).mul_right _))
    have h_le_4472 := y _ (fun x => h3.1 ((x.mul_right _).mul_right _)) (by_contra fun x => z _ x h3.2 (dvd_mul_left _ _))
    have : q (N * q N) ≠ q N := fun x => h2.1 (x.dvd.mul_left _)
    have : q (N * q N * q (N * q N)) ≠ q N := fun x => h3.1 ((x.dvd.mul_left _).mul_right _)
    have : q (N * q N * q (N * q N)) ≠ q (N * q N) := fun x => h3.1 (x.dvd.mul_left _)
    omega
  obtain ⟨b, T', nd, hb⟩ := Nat.exists_eq_pow_mul_and_not_dvd (adjoint_relation_of_local_coordinates t).ne' r hr.one_lt.ne'
  have z := Complex.isPrimitiveRoot_exp (r ^ (b + 1)) (pow_ne_zero _ hr.ne_zero)
  generalize Complex.exp _ = ζ at z
  have := adjoin.finiteDimensional ((z.isIntegral (pow_pos hr.pos _)).tower_top (A := ℚ))
  have finite_of_separating_valuations : ∀ {p} (v : Pad_200 p), ¬ p ∣ N * l * r → v.σ ζ = ζ ^ p := fun v x =>
    frobenius_eq_pow_of_root_of_unity v (fun y => x ((v.hp.1.dvd_of_dvd_pow y).mul_left _)) z.pow_eq_one (v.fr ζ).2
  by_contra nonarchimedean_sum_le_one_mul
  have key : ∀ x : projection_sum_smul_eq_self k, π x = π ⟨σ, hσ⟩ → ∃ p, x.1 ζ = ζ ^ p ∧ ζ ^ p ^ c.factorial = ζ := fun x e => by
    obtain ⟨p, v, d, o, s⟩ := abs_charpoly_coeff_le k (k ⊔ E ⊔ ℚ⟮ζ⟯) x (N * l * r) inferInstance (le_sup_left.trans le_sup_left) x.2
      (mul_pos (mul_pos is_compatible_lie_extension hl.pos) hr.pos)
    have e' : π ⟨v.σ, o.exists_base_coordinates_of_galois_stable_line⟩ = π x := QuotientGroup.eq.2 (hE _ fun y m =>
      v.σ.symm_apply_eq.2 (s y (le_sup_left (a := k ⊔ E) (le_sup_right (a := k) m))).symm)
    have exists_continuous_polynomial_divided_difference := ha.trans (orderOf_dvd_of_pow_eq_one (n := c * exists_monic_division_degree_bound c p) (by
      rw [← e, ← e', ← map_pow]; exact (hπ _).2 (H p v (fun y => d (y.mul_right _)) o)))
    refine ⟨p, (s _ (le_sup_right (a := k ⊔ E) (mem_adjoin_simple_self ℚ ζ))).symm.trans (finite_of_separating_valuations v d), ?_⟩
    have p1 := Nat.one_lt_pow c.factorial_ne_zero v.hp.1.one_lt
    rw [← pow_sub_one_mul (by omega), (z.pow_eq_one_iff_dvd _).2 (by_contra fun y => nonarchimedean_sum_le_one_mul ?_), one_mul]
    obtain ⟨β, B', nb, hB⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.sub_pos_of_lt p1).ne' r hr.one_lt.ne'
    have h_loc_2897 : r ^ β ∣ T t := hb ▸ (pow_dvd_pow r (not_lt.1 fun x => y (hB ▸ (pow_dvd_pow r x).mul_right _))).mul_right _
    refine dvd_trans (Nat.Coprime.dvd_of_dvd_mul_right (n := p ^ c * B' ^ (c * c)) (Nat.Coprime.pow_left _ (Nat.Coprime.mul_right
      (((Nat.coprime_primes hr v.hp.1).2 fun x => d (x.symm.dvd.mul_left _)).pow_right _) ((hr.coprime_iff_not_dvd.2 nb).pow_right _)))
      (exists_continuous_polynomial_divided_difference.trans ?_)) (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (h_loc_2897.trans matrix_submodule_bound_combined) _))
    rw [show c * c * (r ^ β) ^ (c * c) * (p ^ c * B' ^ (c * c)) = c * (c * p ^ c * ∏ _i ∈ Finset.Icc 1 c, (r ^ β * B') ^ c) by
      rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]; ring, ← hB]
    exact mul_dvd_mul_left _ (mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_dvd _ _ fun i m => pow_dvd_pow_of_dvd
      (Nat.pow_sub_one_dvd_pow_sub_one p (Nat.dvd_factorial (Finset.mem_Icc.1 m).1 (Finset.mem_Icc.1 m).2)) _))
  obtain ⟨p, e1, f1⟩ := key _ rfl
  obtain ⟨p', e2, f2⟩ := key (⟨σ, hσ⟩ * ⟨(w t).σ, t2.exists_base_coordinates_of_galois_stable_line⟩ ^ (c * exists_monic_division_degree_bound c (q t))) (by
    rw [map_mul, (hπ (_ ^ _)).2 (H _ (w t) (fun y => t1 (y.mul_right _)) t2), mul_one])
  have spe_100 := (automorphism_pow_apply_of_power e2 c.factorial).symm.trans (automorphism_pow_apply_of_power (q := p * q t ^ (c * exists_monic_division_degree_bound c (q t))) (by
    rw [pow_mul ζ, ← e1, ← map_pow, ← automorphism_pow_apply_of_power (finite_of_separating_valuations (w t) t1)]; rfl) c.factorial)
  rw [f2, mul_pow, pow_mul, f1, ← pow_sub_one_mul (pow_ne_zero _ (pow_ne_zero _ (q0 t).ne')), eq_comm,
    mul_eq_right₀ (z.ne_zero (pow_ne_zero _ hr.ne_zero)), z.pow_eq_one_iff_dvd] at spe_100
  exact nd (Nat.dvd_of_mul_dvd_mul_left (pow_pos hr.pos b) (pow_succ r b ▸ hb ▸ spe_100))

end finite_scale_index.has_prescribed_valuation_exponents
