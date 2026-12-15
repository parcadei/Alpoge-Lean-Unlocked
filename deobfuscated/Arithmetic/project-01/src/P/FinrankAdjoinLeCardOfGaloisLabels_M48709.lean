import P.FieldRangeLeOfRatiosGenerate_M73263
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1.admissible_local_sections.PolynomialDifferentials_2
open MvPolynomial Filter E291425
noncomputable section
variable {L τ τ' : Type} [Field L]

abbrev IntermediateFieldHeight : Filter ℕ := hyperfilter ℕ
abbrev coordinate_subspace_1 (L : Type) : Type := Germ IntermediateFieldHeight L
def π : (ℕ → L) →+* coordinate_subspace_1 L := Germ.coeRingHom IntermediateFieldHeight
abbrev ev (L : Type) [Field L] (n : ℕ) : (ℕ → L) →+* L := Pi.evalRingHom (fun _ => L) n
theorem proj_eq_iff_eventually_eq {a b : ℕ → L} : π a = π b ↔ ∀ᶠ n in IntermediateFieldHeight, a n = b n := Germ.coe_eq
theorem projection_zero_iff_eventually_zero {a : ℕ → L} : π a = 0 ↔ ∀ᶠ n in IntermediateFieldHeight, a n = 0 := by rw [← map_zero π, proj_eq_iff_eventually_eq]; rfl
theorem pi_ne_zero_iff_eventually_ne_zero {a : ℕ → L} : π a ≠ 0 ↔ ∀ᶠ n in IntermediateFieldHeight, a n ≠ 0 := projection_zero_iff_eventually_zero.not.trans Ultrafilter.eventually_not.symm
theorem eventually_zero_iff_projection_zero (a : ℕ → L) : ∀ᶠ n in IntermediateFieldHeight, a n = 0 ↔ π a = 0 := by
  by_cases h : π a = 0
  · exact (projection_zero_iff_eventually_zero.1 h).mono fun _ e => iff_of_true e h
  · exact (pi_ne_zero_iff_eventually_ne_zero.1 h).mono fun _ e => iff_of_false e h
theorem projection_surjective : Function.Surjective (π (L := L)) := Quot.mk_surjective
theorem exists_coordinate_representatives (z : τ → coordinate_subspace_1 L) : ∃ y : ℕ → τ → L, z = fun i => π fun n => y n i := by
  choose y hy using fun i => projection_surjective (z i)
  exact ⟨fun n i => y i n, funext fun i => (hy i).symm⟩
theorem aut_100 [Finite τ] {y : ℕ → τ → L} : (fun i => π fun n => y n i) = 0 ↔ ∀ᶠ n in IntermediateFieldHeight, y n = 0 := by
  simp only [funext_iff, Pi.zero_apply, projection_zero_iff_eventually_zero, eventually_all]
theorem integral_matrix_hypotheses_forall {X : Type} {Φ : ℕ → X → Prop} (h : ∀ x : ℕ → X, ∀ᶠ n in IntermediateFieldHeight, Φ n (x n)) : ∀ᶠ n in IntermediateFieldHeight, ∀ x, Φ n x := by
  by_contra c
  replace c := (Ultrafilter.eventually_not.2 c).mono fun _ => not_forall.1
  obtain ⟨_, x₀, -⟩ := c.exists
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨x, hx⟩ := c.choice
  obtain ⟨_, a, b⟩ := (hx.and (h x)).exists
  exact a b
theorem eventually_eq_of_finite {m : ℕ → ℕ} {b : ℕ} (h : ∀ᶠ n in IntermediateFieldHeight, m n ≤ b) : ∃ k ≤ b, ∀ᶠ n in IntermediateFieldHeight, m n = k :=
  (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic b)).1 (h.mono fun n e => ⟨m n, e, rfl⟩)
theorem ofl_100 [IsAlgClosed L] : IsAlgClosed (coordinate_subspace_1 L) := .of_exists_root _ fun p hm hi => by
  obtain ⟨P, rfl, h1, h2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (Polynomial.mem_lifts_of_surjective projection_surjective p) hm
  choose x hx using fun i => IsAlgClosed.exists_root (P.map (ev L i))
    (Polynomial.natDegree_pos_iff_degree_pos.1 (by rw [h2.natDegree_map, h1]; exact hi.natDegree_pos)).ne'
  refine ⟨π x, ?_⟩
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, show P.eval x = 0 from funext fun i =>
    (Polynomial.eval₂_at_apply (ev L i) x).symm.trans ((Polynomial.eval_map _ _).symm.trans (hx i)), map_zero]

def TwoPointTestFunction (A : ℕ → MvPolynomial τ L) (B : MvPolynomial τ (coordinate_subspace_1 L)) : Prop :=
  ∃ P : MvPolynomial τ (ℕ → L), map π P = B ∧ ∀ᶠ n in IntermediateFieldHeight, map (ev L n) P = A n
theorem exists_ultralimit_functional [Finite τ] {A : ℕ → MvPolynomial τ L} {b : ℕ} (h : ∀ᶠ n in IntermediateFieldHeight, (A n).totalDegree ≤ b) : ∃ B, TwoPointTestFunction A B := by
  classical
  refine ⟨_, ∑ α ∈ (Finsupp.finite_of_degree_le (σ := τ) b).toFinset, monomial α fun n => (A n).coeff α, rfl,
    h.mono fun n e => MvPolynomial.ext _ _ fun α => ?_⟩
  simp only [coeff_map, coeff_sum, coeff_monomial, Finset.sum_ite_eq', Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  split_ifs with c
  · rfl
  · exact (coeff_eq_zero_of_totalDegree_lt (e.trans_lt (not_le.1 c))).symm
theorem exists_germ_eval_representation (B : MvPolynomial τ (coordinate_subspace_1 L)) : ∃ A, TwoPointTestFunction A B := by
  obtain ⟨P, rfl⟩ := map_surjective π projection_surjective B
  exact ⟨_, P, rfl, .of_forall fun _ => rfl⟩
theorem is_unit_at_iff_valuation_eq_one {K : Type} [Field K] {P : MvPolynomial τ K} : IsUnit P ↔ P ≠ 0 ∧ P.totalDegree = 0 :=
  ⟨fun h => ⟨h.ne_zero, (isUnit_iff_totalDegree_of_isReduced.1 h).2⟩, fun h => isUnit_iff_totalDegree_of_isReduced.2
    ⟨Ne.isUnit fun e => h.1 (by rw [totalDegree_eq_zero_iff_eq_C.1 h.2, e, map_zero]), h.2⟩⟩
namespace TwoPointTestFunction
variable {A A' : ℕ → MvPolynomial τ L} {B B' : MvPolynomial τ (coordinate_subspace_1 L)}
theorem congr (h : TwoPointTestFunction A B) (e : ∀ᶠ n in IntermediateFieldHeight, A n = A' n) : TwoPointTestFunction A' B :=
  h.imp fun _ p => ⟨p.1, (p.2.and e).mono fun _ a => a.1.trans a.2⟩
theorem coeff (h : TwoPointTestFunction A B) (α) : B.coeff α = π fun n => (A n).coeff α := by
  obtain ⟨P, rfl, e⟩ := h
  rw [coeff_map, proj_eq_iff_eventually_eq]
  exact e.mono fun n e => by rw [← e, coeff_map]; rfl
theorem log_has_finite_support_of_finite_ne_one (h : TwoPointTestFunction A B) : ∀ᶠ n in IntermediateFieldHeight, (A n).support = B.support := by
  obtain ⟨P, rfl, e⟩ := h
  filter_upwards [e, (eventually_all_finset P.support).2 fun α _ => eventually_zero_iff_projection_zero (P.coeff α)] with n e u
  ext α
  rw [← e, mem_support_iff, mem_support_iff, coeff_map, coeff_map]
  by_cases c : P.coeff α = 0
  · rw [c, map_zero, map_zero]; exact iff_of_false (fun e => e rfl) fun e => e rfl
  · exact (u α (mem_support_iff.2 c)).not
theorem iff (h : TwoPointTestFunction A B) (p : Finset (τ →₀ ℕ) → Prop) : p B.support ↔ ∀ᶠ n in IntermediateFieldHeight, p (A n).support :=
  ⟨fun a => h.log_has_finite_support_of_finite_ne_one.mono fun _ e => e ▸ a, fun a => let ⟨_, u, v⟩ := (a.and h.log_has_finite_support_of_finite_ne_one).exists; v ▸ u⟩
theorem exists_bounded_local_ideal_expansion (h : TwoPointTestFunction A B) : B = 0 ↔ ∀ᶠ n in IntermediateFieldHeight, A n = 0 := by simpa only [support_eq_empty] using h.iff (· = ∅)
theorem exists_compatible_valuation_family (h : TwoPointTestFunction A B) {M : Type} [AddCommMonoid M] (w : τ → M) (e : M) :
    B.IsWeightedHomogeneous w e ↔ ∀ᶠ n in IntermediateFieldHeight, (A n).IsWeightedHomogeneous w e := by
  simpa only [mem_support_iff, IsWeightedHomogeneous] using h.iff fun s => ∀ ⦃d⦄, d ∈ s → Finsupp.weight w d = e
theorem hom (h : TwoPointTestFunction A B) (e : ℕ) : B.IsHomogeneous e ↔ ∀ᶠ n in IntermediateFieldHeight, (A n).IsHomogeneous e := h.exists_compatible_valuation_family 1 e
theorem finrank_adjoin_le_card_of_galois_labels (h : TwoPointTestFunction A B) : ∀ᶠ n in IntermediateFieldHeight, (A n).totalDegree = B.totalDegree :=
  h.log_has_finite_support_of_finite_ne_one.mono fun _ e => by rw [totalDegree, totalDegree, e]
theorem exists_adjoin_coeffs_of_valuation_cover (h : TwoPointTestFunction A B) : IsUnit B ↔ ∀ᶠ n in IntermediateFieldHeight, IsUnit (A n) := by
  simpa only [is_unit_at_iff_valuation_eq_one, totalDegree, ne_eq, support_eq_empty] using
    h.iff fun s => s ≠ ∅ ∧ (s.sup fun d => d.sum fun _ e => e) = 0
theorem mul (h : TwoPointTestFunction A B) (h' : TwoPointTestFunction A' B') : TwoPointTestFunction (fun n => A n * A' n) (B * B') := by
  obtain ⟨P, rfl, e⟩ := h
  obtain ⟨P', rfl, e'⟩ := h'
  exact ⟨P * P', map_mul _ _ _, (e.and e').mono fun n a => by rw [map_mul, a.1, a.2]⟩
theorem fg_adjoin_and_is_transcendence_basis (h : TwoPointTestFunction A B) (h' : TwoPointTestFunction A' B') : TwoPointTestFunction (fun n => A n - A' n) (B - B') := by
  obtain ⟨P, rfl, e⟩ := h
  obtain ⟨P', rfl, e'⟩ := h'
  exact ⟨P - P', map_sub _ _ _, (e.and e').mono fun n a => by rw [map_sub, a.1, a.2]⟩
theorem eq (h : TwoPointTestFunction A B) (h' : TwoPointTestFunction A' B') : B = B' ↔ ∀ᶠ n in IntermediateFieldHeight, A n = A' n := by
  simpa only [sub_eq_zero] using (h.fg_adjoin_and_is_transcendence_basis h').exists_bounded_local_ideal_expansion
theorem C (c : ℕ → L) : TwoPointTestFunction (fun n => (C (c n) : MvPolynomial τ L)) (C (π c)) :=
  ⟨MvPolynomial.C c, map_C _ _, .of_forall fun _ => map_C _ _⟩
theorem const (G : MvPolynomial τ L) : TwoPointTestFunction (fun _ => G) (map (π.comp (Pi.constRingHom ℕ L)) G) :=
  ⟨map (Pi.constRingHom ℕ L) G, map_map _ _ _, .of_forall fun _ => (map_map _ _ _).trans (map_id G)⟩
theorem is_homogeneous_bind_bihomogeneous [Finite τ] {g : ℕ → τ → MvPolynomial τ' L} {g' : τ → MvPolynomial τ' (coordinate_subspace_1 L)} (hg : ∀ i, TwoPointTestFunction (fun n => g n i) (g' i))
    (h : TwoPointTestFunction A B) : TwoPointTestFunction (fun n => bind₁ (g n) (A n)) (bind₁ g' B) := by
  obtain ⟨P, rfl, e⟩ := h
  choose Q bracket_quadratic_form_le definable_formula_exists_arrays using hg
  exact ⟨bind₁ Q P, by rw [map_bind₁, funext bracket_quadratic_form_le], (e.and (eventually_all.2 definable_formula_exists_arrays)).mono fun n a => by
    rw [map_bind₁, funext a.2, a.1]⟩
theorem eval (h : TwoPointTestFunction A B) (y : ℕ → τ → L) : eval (fun i => π fun n => y n i) B = π fun n => eval (y n) (A n) := by
  obtain ⟨P, rfl, e⟩ := h
  rw [show (fun i => π fun n => y n i) = π ∘ fun i n => y n i from rfl, ← map_eval, proj_eq_iff_eventually_eq]
  refine e.mono fun n e => ?_
  rw [← e, show y n = ev L n ∘ fun i n => y n i from rfl, ← map_eval, Pi.evalRingHom_apply]
theorem galois_prime_set_estimate (h : TwoPointTestFunction A B) (h' : TwoPointTestFunction A' B') (d : B ∣ B') : ∀ᶠ n in IntermediateFieldHeight, A n ∣ A' n := by
  obtain ⟨c, rfl⟩ := d
  obtain ⟨c', hc⟩ := exists_germ_eval_representation c
  exact ((h'.eq (h.mul hc)).1 rfl).mono fun n e => ⟨_, e⟩
theorem pol_102 [Finite τ] (h : TwoPointTestFunction A B) (p : ∀ᶠ n in IntermediateFieldHeight, Prime (A n)) : Prime B := by
  refine Irreducible.prime ⟨fun u => ?_, fun a b e => ?_⟩
  · obtain ⟨_, x, y⟩ := (p.and (h.exists_adjoin_coeffs_of_valuation_cover.1 u)).exists
    exact x.not_unit y
  · obtain ⟨a', ha⟩ := exists_germ_eval_representation a
    obtain ⟨b', hb⟩ := exists_germ_eval_representation b
    rw [ha.exists_adjoin_coeffs_of_valuation_cover, hb.exists_adjoin_coeffs_of_valuation_cover, ← Ultrafilter.eventually_or]
    exact (p.and ((h.eq (ha.mul hb)).1 e)).mono fun n x => x.1.irreducible.isUnit_or_isUnit x.2
end TwoPointTestFunction
theorem isolated_zero_iff_eventually [Finite τ] [Finite τ'] {g : ℕ → τ → MvPolynomial τ' L} {g' : τ → MvPolynomial τ' (coordinate_subspace_1 L)}
    (hg : ∀ i, TwoPointTestFunction (fun n => g n i) (g' i)) :
    (∀ t, (∀ i, eval t (g' i) = 0) → t = 0) ↔ ∀ᶠ n in IntermediateFieldHeight, ∀ t, (∀ i, eval t (g n i) = 0) → t = 0 := by
  have k : ∀ y : ℕ → τ' → L, (∀ i, eval (fun i => π fun n => y n i) (g' i) = 0) ↔ ∀ᶠ n in IntermediateFieldHeight, ∀ i, eval (y n) (g n i) = 0 :=
    fun y => by simp only [fun i => (hg i).eval y, projection_zero_iff_eventually_zero, eventually_all]
  refine ⟨fun h => integral_matrix_hypotheses_forall fun y => Ultrafilter.eventually_imp.2 fun a => aut_100.1 (h _ ((k y).2 a)), fun h t a => ?_⟩
  obtain ⟨y, rfl⟩ := exists_coordinate_representatives t
  exact aut_100.2 ((h.and ((k y).1 a)).mono fun n e => e.1 _ e.2)
theorem exists_two_point_realization {m : ℕ} {ι : ℕ → Fin 3 → GeneratedDegreeBound L 1} {q : ℕ → GeneratedDegreeBound L 2} (h : ∀ᶠ n in IntermediateFieldHeight, IntegralFieldRealization m (ι n) (q n)) :
    ∃ ι' q', IntegralFieldRealization m ι' q' ∧ (∀ i, TwoPointTestFunction (fun n => ι n i) (ι' i)) ∧ TwoPointTestFunction q q' := by
  choose ι' a using fun i => exists_ultralimit_functional (h.mono fun n e => (e.hom.1 i).totalDegree_le)
  obtain ⟨q', b⟩ := exists_ultralimit_functional (h.mono fun n e => e.hom.2.totalDegree_le)
  exact ⟨ι', q', ⟨⟨fun i => ((a i).hom m).2 (h.mono fun n e => e.hom.1 i), (b.hom m).2 (h.mono fun n e => e.hom.2)⟩,
    (isolated_zero_iff_eventually a).2 (h.mono fun n e => e.nz), b.pol_102 (h.mono fun n e => e.prime),
    (TwoPointTestFunction.is_homogeneous_bind_bihomogeneous a b).exists_bounded_local_ideal_expansion.2 (h.mono fun n e => e.on)⟩, a, b⟩
theorem finite_prime_indices_dvd {R I : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] {q : I → R} (p : ∀ n, Prime (q n))
    (ne : ∀ i j, q i ∣ q j → i = j) {G : R} (h : G ≠ 0) : {n | q n ∣ G}.Finite := by
  classical
  refine ((UniqueFactorizationMonoid.factors G).toFinset.finite_toSet.biUnion (t := fun r => {n | Associated (q n) r})
    fun r _ => Set.Subsingleton.finite fun i a j b => ne i j (a.trans b.symm).dvd).subset fun n d => ?_
  obtain ⟨r, a, b⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd h (p n).irreducible d
  exact Set.mem_biUnion (Finset.mem_coe.2 (Multiset.mem_toFinset.2 a)) b
theorem homogeneous_bind_of_weighted {K M : Type} [CommRing K] [AddCommMonoid M] {w : τ → M} {e : M} {R : MvPolynomial τ K}
    (h : R.IsWeightedHomogeneous w e) (l : M →+ ℕ) {g : τ → MvPolynomial τ' K} (hg : ∀ i, (g i).IsHomogeneous (l (w i))) :
    (bind₁ g R).IsHomogeneous (l e) := by
  rw [R.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [bind₁_monomial, ← h (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum, map_sum]
  refine (IsHomogeneous.prod _ _ _ fun i _ => ?_).C_mul _
  rw [map_nsmul, smul_eq_mul, mul_comm]
  exact (hg i).pow _
theorem eval_bind_2 {K : Type} [CommRing K] (y : τ' → K) (g : τ → MvPolynomial τ' K) (R : MvPolynomial τ K) :
    eval y (bind₁ g R) = eval (fun i => eval y (g i)) R := aeval_bind₁ y g R

end
end AlgebraicCoordinates_1.admissible_local_sections.PolynomialDifferentials_2
