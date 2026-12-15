import P.TransformMono_M84321

noncomputable section
namespace w_arith.UniformTestBounds.ValuedPolynomialExtensions_3
open has_bounded_polynomial_representation.V Polynomial IntermediateField IsLocalRing Module

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem exists_polynomial_over_valuation_subring {W : ValuationSubring K} {q : K[X]} (hq : ∀ n, q.coeff n ∈ W) :
    ∃ P : W[X], P.map (algebraMap W K) = q :=
  (mem_lifts q).1 ((lifts_iff_coeff_lifts q).2 fun n => ⟨⟨_, hq n⟩, rfl⟩)

theorem polynomial_valuation_sub (f : L) {x y : L} {p q : K[X]} (hp : polynomial_valuation_condition_at_pair f x p) (hq : polynomial_valuation_condition_at_pair f y q) :
    polynomial_valuation_condition_at_pair f (x - y) (p - q) := by
  rw [polynomial_valuation_condition_at_pair, map_sub, AddSubgroupClass.coe_sub, hp, hq, map_sub]

def valuation_linear_map (W : ValuationSubring K) (f : L) : L →ₗ[W] L where
  toFun x := f * x
  map_add' := mul_add f
  map_smul' c x := by change f * ((c : K) • x) = (c : K) • (f * x); rw [mul_smul_comm]

theorem multiplication_map_apply (W : ValuationSubring K) (f x : L) : valuation_linear_map W f x = f * x := rfl

theorem subring_smul_eq_1 {W : ValuationSubring K} {a : K} (ha : a ∈ W) (x : L) : (⟨a, ha⟩ : W) • x = a • x := rfl

theorem bounded_adjoin_generator_1 (W : ValuationSubring K) {r : ℕ} (e : Fin r → L) (j : Fin r) : bounded_adjoin_representation W.toSubring e (e j) := by
  classical
  exact ⟨Pi.single j 1, fun i => by by_cases hij : i = j <;> simp [hij], by simp [Pi.single_apply]⟩

theorem fg_of_bounded_adjoin_repr {W : ValuationSubring K} {r : ℕ} {e : Fin r → L} {S : Submodule W L}
    (he : ∀ x, bounded_adjoin_representation W.toSubring e x ↔ x ∈ S) : S.FG := by
  have hlo_136 : S = Submodule.span W (Set.range e) := by
    refine le_antisymm (fun x hx => ?_)
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (he _).1 (bounded_adjoin_generator_1 W e j)))
    obtain ⟨a, ha, hx⟩ := (he x).2 hx
    rw [hx]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [← subring_smul_eq_1 (W := W) (ha j)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [hlo_136]
  exact Submodule.fg_span (Set.finite_range e)

theorem residue_independent_cover_bound {W : ValuationSubring K} {f : L} {r : ℕ} {e : Fin r → L} {S : Submodule W L}
    (he : ∀ x, bounded_adjoin_representation W.toSubring e x ↔ x ∈ S) (hS : ∀ x ∈ S, ∀ V ∈ exists_bounded_irreducible_cover W f, x ∈ V.V)
    (hli : LinearIndependent (ResidueField W) (fun i (V : exists_bounded_irreducible_cover W f) => V.1.dist_le_of_rare_residue_error (e i)))
    {w : L} (hw : w ∈ S) (h0 : ∀ V ∈ exists_bounded_irreducible_cover W f, V.dist_le_of_rare_residue_error w = 0) : w ∈ maximalIdeal W • S := by
  have bra_100 : ∀ j, e j ∈ S := fun j => (he _).1 (bounded_adjoin_generator_1 W e j)
  obtain ⟨a, ha, hwa⟩ := (he w).2 hw
  have ha' : ∀ j, a j ∈ W := ha
  have ha0 : ∀ j, residue W ⟨a j, ha' j⟩ = 0 := by
    refine Fintype.linearIndependent_iff.1 hli (fun j => residue W ⟨a j, ha' j⟩) ?_
    funext V
    rw [Finset.sum_apply, Pi.zero_apply, ← h0 V.1 V.2, hwa]
    have hmem : ∀ j ∈ Finset.univ, a j • e j ∈ V.1.V := fun j _ => by
      rw [Algebra.smul_def]; exact mul_mem ((V.1.above (a j)).2 (ha' j)) (hS _ (bra_100 j) V.1 V.2)
    rw [(residue_sum_smul_2 V.1 _ _ hmem).2]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h_loc_24662 := hS _ (bra_100 j) V.1 V.2
    rw [Pi.smul_apply, Algebra.smul_def (a j), V.1.reduce_prime_pow_mul ((V.1.above (a j)).2 (ha' j)) h_loc_24662]
    rw [show algebraMap K L (a j) = algebraMap K L ((⟨a j, ha' j⟩ : W) : K) from rfl, V.1.map_algebra_map_eq_algebra_map_residue,
      ← Algebra.smul_def]
  rw [hwa]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [← subring_smul_eq_1 (W := W) (ha' j)]
  exact Submodule.smul_mem_smul ((residue_eq_zero_iff _).1 (ha0 j)) (bra_100 j)

theorem independence_of_independent_residues {W : ValuationSubring K} {f : L} {r : ℕ} {e : Fin r → L} {S N : Submodule W L}
    (he : ∀ x, bounded_adjoin_representation W.toSubring e x ↔ x ∈ S) (hS : ∀ x ∈ S, ∀ V ∈ exists_bounded_irreducible_cover W f, x ∈ V.V)
    (hli : LinearIndependent (ResidueField W) (fun i (V : exists_bounded_irreducible_cover W f) => V.1.dist_le_of_rare_residue_error (e i)))
    (hN : ∀ x ∈ S, ∃ y ∈ N, x - y ∈ S ∧ ∀ V ∈ exists_bounded_irreducible_cover W f, V.dist_le_of_rare_residue_error (x - y) = 0) : S ≤ N := by
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal W) (fg_of_bounded_adjoin_repr he)
    (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge fun x hx => ?_
  obtain ⟨y, hy, h1, h2⟩ := hN x hx
  have ex : x = y + (x - y) := by ring
  rw [ex]
  exact Submodule.add_mem_sup hy (residue_independent_cover_bound he hS hli h1 h2)

theorem polynomial_valuation_mul_basis {W : ValuationSubring K} {f : L} {d : ℕ} (β : Fin d → L) {x y z : L} {P has_bounded_polynomial_representation Int_100 : Fin d → W[X]}
    (hP : ∀ a, polynomial_valuation_condition_at_pair f (x * β a) ((P a).map (algebraMap W K)))
    (hPa : ∀ a, polynomial_valuation_condition_at_pair f (y * β a) ((has_bounded_polynomial_representation a).map (algebraMap W K)))
    (hPb : ∀ a, polynomial_valuation_condition_at_pair f (z * β a) ((Int_100 a).map (algebraMap W K)))
    (h_mem_1416 : ∀ a, (P a).map (residue W) = (has_bounded_polynomial_representation a).map (residue W) + X * (Int_100 a).map (residue W)) :
    ∃ q : Fin d → W[X], (∀ a, polynomial_valuation_condition_at_pair f ((x - (y + f * z)) * β a) ((q a).map (algebraMap W K))) ∧
      ∀ a, (q a).map (residue W) = 0 := by
  refine ⟨fun a => P a - (has_bounded_polynomial_representation a + X * Int_100 a), fun a => ?_, fun a => ?_⟩
  · have e : (x - (y + f * z)) * β a = x * β a - (y * β a + f * (z * β a)) := by ring
    rw [e]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X]
    exact polynomial_valuation_sub f (hP a) (polynomial_valuation_add f (hPa a) (polynomial_valuation_mul_generator f (hPb a)))
  · simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X]
    rw [h_mem_1416 a, sub_self]

theorem mem_coordinate_space_iff {W : ValuationSubring K} {f : L} {d : ℕ} {β : Basis (Fin d) K⟮f⟯ L} {n : ℕ} {v} :
    v ∈ T W f β n ↔ ∃ x ∈ coordinate_pair_subspace W f n, ∃ P : Fin d → W[X],
      (∀ a, polynomial_valuation_condition_at_pair f (x * β a) ((P a).map (algebraMap W K))) ∧ v = fun a => (P a).map (residue W) := Iff.rfl

theorem approx [IsAlgClosed K] [Mie_100 K L] {W : ValuationSubring K} {f : L} {d : ℕ} (β : Basis (Fin d) K⟮f⟯ L)
    (pair_eq_code_of_equality : f ≠ 0) (hfc : ∀ V ∈ exists_bounded_irreducible_cover W f, f ∈ V.V) {n : ℕ}
    (hz : ∀ w, (∀ V ∈ exists_bounded_irreducible_cover W f, w ∈ V.V) → ∀ q : Fin d → W[X],
      (∀ a, polynomial_valuation_condition_at_pair f (w * β a) ((q a).map (algebraMap W K))) → (∀ a, (q a).map (residue W) = 0) →
        ∀ V ∈ exists_bounded_irreducible_cover W f, V.dist_le_of_rare_residue_error w = 0)
    (hT : ∀ v ∈ T W f β (n + 1), ∃ a ∈ T W f β n, ∃ b ∈ T W f β n, v = a + (X : (ResidueField W)[X]) • b)
    {x : L} (hx : x ∈ coordinate_pair_subspace W f (n + 1)) (hl : ∀ a, ∃ P : W[X], polynomial_valuation_condition_at_pair f (x * β a) (P.map (algebraMap W K))) :
    ∃ y ∈ coordinate_pair_subspace W f n ⊔ (coordinate_pair_subspace W f n).map (valuation_linear_map W f), x - y ∈ coordinate_pair_subspace W f (n + 1) ∧ ∀ V ∈ exists_bounded_irreducible_cover W f, V.dist_le_of_rare_residue_error (x - y) = 0 := by
  choose P hP using hl
  obtain ⟨u, hu, v, wed_100, h_mem_1416⟩ := hT _ (mem_coordinate_space_iff.2 ⟨x, hx, P, hP, rfl⟩)
  obtain ⟨y, hy, has_bounded_polynomial_representation, hPa, map_partial_sum⟩ := mem_coordinate_space_iff.1 hu
  obtain ⟨z, hz', Int_100, hPb, ev⟩ := mem_coordinate_space_iff.1 wed_100
  have h_loc_20523 : ∀ a, (P a).map (residue W) = (has_bounded_polynomial_representation a).map (residue W) + X * (Int_100 a).map (residue W) := fun a => by
    have := congrFun h_mem_1416 a
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_partial_sum, ev] at this
    exact this
  obtain ⟨q, hq, tan_101⟩ := polynomial_valuation_mul_basis β hP hPa hPb h_loc_20523
  have hw : x - (y + f * z) ∈ coordinate_pair_subspace W f (n + 1) :=
    sub_mem hx (add_mem (coordinate_subspace_le_succ W f pair_eq_code_of_equality hy) (mul_mem_coordinate_subspace_succ W f pair_eq_code_of_equality hfc hz'))
  refine ⟨y + f * z, Submodule.add_mem_sup hy ?_, hw, hz _ ((exists_pole_bound_and_integral W f).1 hw).2 q hq tan_101⟩
  exact Submodule.mem_map.2 ⟨z, hz', multiplication_map_apply W f z⟩

theorem mul_mono_mem_span {A : Subring L} (G : Submodule A L) {c x : L} (hc : c ∈ A) (hx : x ∈ G) : c * x ∈ G :=
  G.smul_mem ⟨c, hc⟩ hx

theorem bounded_adjoin_representation_extension {W : ValuationSubring K} {f : L} (S : ℕ → Submodule W L) (mono : ∀ n, S n ≤ S (n + 1)) {n₀ : ℕ}
    (step : ∀ n, n₀ ≤ n → S (n + 1) ≤ S n ⊔ (S n).map (valuation_linear_map W f)) {r : ℕ} {e : Fin r → L}
    (he : ∀ x ∈ S n₀, bounded_adjoin_representation W.toSubring e x) (G : Submodule (gen W.toSubring {f}) L) (hG : ∀ j, e j ∈ G) :
    ∀ m, ∀ x ∈ S m, x ∈ G := by
  have hmono : ∀ {m n : ℕ}, m ≤ n → S m ≤ S n := fun hmn => monotone_nat_of_le_succ mono hmn
  have base : ∀ x ∈ S n₀, x ∈ G := fun x hx => by
    obtain ⟨a, ha, hx⟩ := he x hx
    rw [hx]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Algebra.smul_def]
    exact mul_mono_mem_span G (algebra_map_mem_gen_1 (ha j)) (hG j)
  intro m
  induction m with
  | zero => exact fun x hx => base x (hmono (Nat.zero_le _) hx)
  | succ m ih =>
    intro x hx
    by_cases hm : m + 1 ≤ n₀
    · exact base x (hmono hm hx)
    · obtain ⟨y, hy, z, hz, e1⟩ := Submodule.mem_sup.1 (step m (by omega) hx)
      obtain ⟨z', hz', e2⟩ := Submodule.mem_map.1 hz
      rw [← e1, ← e2, multiplication_map_apply]
      exact G.add_mem (ih y hy) (mul_mono_mem_span G (coordinate_mem_generated_field (Set.mem_singleton f)) (ih z' hz'))

end w_arith.UniformTestBounds.ValuedPolynomialExtensions_3
