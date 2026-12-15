import Mathlib

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.MatrixPolynomial_1
open Matrix

section PolynomialGrowthFiltration
variable {W : Type} [CommRing W]
open Polynomial
def sec_103 (W : Type) [CommRing W] : W[X] →+* MvPowerSeries (Fin 1) W := eval₂RingHom MvPowerSeries.C (MvPowerSeries.X 0)
theorem map_constant_power_series (a : W) : sec_103 W (C a) = MvPowerSeries.C a := eval₂_C _ _
theorem polynomial_series_x : sec_103 W X = MvPowerSeries.X 0 := eval₂_X _ _
theorem exists_combined_theta_data (s : Fin 1 →₀ ℕ) : s = Finsupp.single 0 (s 0) := Finsupp.ext fun i => by rw [Subsingleton.elim i 0, Finsupp.single_eq_same]
theorem coeff_univariate_series (q : W[X]) (s : Fin 1 →₀ ℕ) : MvPowerSeries.coeff s (sec_103 W q) = q.coeff (s 0) := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, ha, hb, coeff_add]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_constant_power_series, polynomial_series_x, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow, coeff_C_mul,
      coeff_X_pow]
    congr 2
    exact propext ⟨fun e => by rw [e, Finsupp.single_eq_same], fun e => e ▸ exists_combined_theta_data s⟩
theorem constant_coeff_comp_automorphy_factor : MvPowerSeries.constantCoeff.comp (sec_103 W) = evalRingHom 0 := Polynomial.ringHom_ext (by simp [map_constant_power_series]) (by simp [polynomial_series_x])
def zero_free_polydisc_iff_ring_bifiltration (p : ℕ) (σ : W →+* W) : W[X] →+* W[X] := eval₂RingHom (C.comp σ) (X ^ p)
theorem substitution_degree_bound_2 (p : ℕ) (σ : W →+* W) (q : W[X]) : (zero_free_polydisc_iff_ring_bifiltration p σ q).natDegree ≤ q.natDegree * p := by
  rw [show zero_free_polydisc_iff_ring_bifiltration p σ = (expand W p : W[X] →+* W[X]).comp (mapRingHom σ) from Polynomial.ringHom_ext (by simp [zero_free_polydisc_iff_ring_bifiltration]) (by simp [zero_free_polydisc_iff_ring_bifiltration])]
  exact (natDegree_expand p _).trans_le (Nat.mul_le_mul_right _ natDegree_map_le)
theorem eval_one_commutes_translation (p : ℕ) (σ : W →+* W) : (evalRingHom 1).comp (zero_free_polydisc_iff_ring_bifiltration p σ) = σ.comp (evalRingHom 1) :=
  Polynomial.ringHom_ext (by simp [zero_free_polydisc_iff_ring_bifiltration]) (by simp [zero_free_polydisc_iff_ring_bifiltration])
theorem section_factor_comp_translation {p : ℕ} {σ : W →+* W} {φ : MvPowerSeries (Fin 1) W →+* MvPowerSeries (Fin 1) W}
    (x : ∀ i, φ (.X i) = .X i ^ p) (c : ∀ a, φ (.C a) = .C (σ a)) : φ.comp (sec_103 W) = (sec_103 W).comp (zero_free_polydisc_iff_ring_bifiltration p σ) :=
  Polynomial.ringHom_ext (by simp [zero_free_polydisc_iff_ring_bifiltration, map_constant_power_series, c]) (by simp [zero_free_polydisc_iff_ring_bifiltration, polynomial_series_x, x])
theorem constant_dvd_iff_dvd_coeff {a : W} {f : MvPowerSeries (Fin 1) W} : .C a ∣ f ↔ ∀ j, a ∣ MvPowerSeries.coeff (Finsupp.single 0 j) f := by
  refine ⟨fun ⟨g, e⟩ j => ⟨_, by rw [e, MvPowerSeries.coeff_C_mul]⟩, fun h => ?_⟩
  choose g e using h
  exact ⟨fun s => g (s 0), MvPowerSeries.ext fun s => ((congrArg (MvPowerSeries.coeff · f) (exists_combined_theta_data s)).trans (e _)).trans
    (MvPowerSeries.coeff_C_mul s (fun s => g (s 0)) a).symm⟩
theorem dvd_eval_one_of_dvd_automorphy_factor {a : W} {q : W[X]} (h : .C a ∣ sec_103 W q) : a ∣ q.eval 1 := by
  obtain ⟨g, rfl⟩ := (C_dvd_iff_dvd_coeff a q).2 fun j => by simpa [coeff_univariate_series] using constant_dvd_iff_dvd_coeff.1 h j
  simp
def ideal_tuple_condition (d : ℕ) (f : MvPowerSeries (Fin 1) W) : Prop := ∃ q : W[X], q.natDegree ≤ d ∧ sec_103 W q = f
variable {d d' : ℕ} {f g : MvPowerSeries (Fin 1) W}
theorem projective_degree_iff_ratios_mem : ideal_tuple_condition d f ↔ ∀ s : Fin 1 →₀ ℕ, d < s 0 → MvPowerSeries.coeff s f = 0 := by
  refine ⟨fun ⟨q, a, e⟩ s h => by rw [← e, coeff_univariate_series, coeff_eq_zero_of_natDegree_lt (a.trans_lt h)], fun h =>
    ⟨∑ j ∈ Finset.range (d + 1), monomial j (MvPowerSeries.coeff (Finsupp.single 0 j) f), natDegree_sum_le_of_forall_le _ _ fun j a =>
      (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.1 a)), MvPowerSeries.ext fun s => ?_⟩⟩
  simp only [coeff_univariate_series, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with a
  · rw [← exists_combined_theta_data]
  · exact (h s (by omega)).symm
theorem ideal_tuple_condition.mono (a : ideal_tuple_condition d f) (h : d ≤ d') : ideal_tuple_condition d' f := a.imp fun _ b => ⟨b.1.trans h, b.2⟩
theorem ideal_tuple_constant_of_degree_le (a : W) : ideal_tuple_condition d (.C a : MvPowerSeries (Fin 1) W) := ⟨C a, by simp, map_constant_power_series a⟩
theorem ideal_tuple_int_mul (a : ℤ) : ideal_tuple_condition d (a : MvPowerSeries (Fin 1) W) := ⟨a, by simp, map_intCast _ a⟩
theorem ideal_tuple_condition.add (a : ideal_tuple_condition d f) (b : ideal_tuple_condition d g) : ideal_tuple_condition d (f + g) :=
  let ⟨q, a, e⟩ := a; let ⟨q', b, e'⟩ := b; ⟨q + q', natDegree_add_le_of_degree_le a b, by rw [map_add, e, e']⟩
theorem ideal_tuple_condition.mul (a : ideal_tuple_condition d f) (b : ideal_tuple_condition d' g) : ideal_tuple_condition (d + d') (f * g) :=
  let ⟨q, a, e⟩ := a; let ⟨q', b, e'⟩ := b; ⟨q * q', natDegree_mul_le_of_le a b, by rw [map_mul, e, e']⟩
theorem ideal_tuple_condition_sum {ι : Type} (s : Finset ι) {u : ι → MvPowerSeries (Fin 1) W} (h : ∀ i, ideal_tuple_condition d (u i)) : ideal_tuple_condition d (∑ i ∈ s, u i) :=
  Finset.sum_induction _ _ (fun _ _ => ideal_tuple_condition.add) (by simpa using ideal_tuple_int_mul 0) fun i _ => h i
theorem ideal_tuple_condition_sum_prod {ι : Type} (s : Finset ι) {u : ι → MvPowerSeries (Fin 1) W} (h : ∀ i, ideal_tuple_condition d (u i)) : ideal_tuple_condition (s.card * d) (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ideal_tuple_int_mul 1
  | insert i s a ih => rw [Finset.prod_insert a, Finset.card_insert_of_notMem a, add_comm, add_mul, one_mul]; exact (h i).mul ih
theorem ideal_tuple_condition.exists_fraction_of_adjoin_eq {p : ℕ} {σ : W →+* W} {φ : MvPowerSeries (Fin 1) W →+* MvPowerSeries (Fin 1) W}
    (e : φ.comp (sec_103 W) = (sec_103 W).comp (zero_free_polydisc_iff_ring_bifiltration p σ)) (a : ideal_tuple_condition d f) (N : ℕ) : ideal_tuple_condition (d * p ^ N) ((φ ^ N) f) := by
  induction N with
  | zero => simpa using a
  | succ N ih =>
    obtain ⟨q, b, c⟩ := ih
    exact ⟨zero_free_polydisc_iff_ring_bifiltration p σ q, (substitution_degree_bound_2 p σ q).trans (by rw [pow_succ, ← mul_assoc]; exact Nat.mul_le_mul_right _ b), by
      rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ← c]; exact (RingHom.congr_fun e q).symm⟩
variable {n : ℕ} {M M' : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin 1) W)}
theorem total_degree_mul_le_of_add_le (a : ∀ i j, ideal_tuple_condition d (M i j)) (b : ∀ i j, ideal_tuple_condition d' (M' i j)) (i j) : ideal_tuple_condition (d + d') ((M * M') i j) :=
  ideal_tuple_condition_sum Finset.univ fun k => (a i k).mul (b k j)
theorem total_degree_det_le (a : ∀ i j, ideal_tuple_condition d (M i j)) : ideal_tuple_condition (n * d) M.det := by
  rw [det_apply']
  exact ideal_tuple_condition_sum _ fun σ => by simpa using (ideal_tuple_int_mul (d := 0) _).mul (ideal_tuple_condition_sum_prod Finset.univ fun i => a (σ i) i)
theorem ideal_tuple_adjugate (a : ∀ i j, ideal_tuple_condition d (M i j)) (i j) : ideal_tuple_condition (n * d) (M.adjugate i j) := by
  rw [adjugate_apply]
  refine total_degree_det_le fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using ideal_tuple_int_mul 1, by simpa using ideal_tuple_int_mul 0, a u v]
theorem series_condition_iff_nat_degree_le {q : W[X]} : ideal_tuple_condition d (sec_103 W q) ↔ q.natDegree ≤ d := ⟨fun h => natDegree_le_iff_coeff_eq_zero.2 fun j a => by
  simpa [coeff_univariate_series] using projective_degree_iff_ratios_mem.1 h (Finsupp.single 0 j) (by simpa using a), fun h => ⟨q, h, rfl⟩⟩
end PolynomialGrowthFiltration

theorem exists_finite_span_of_integral_generators {k : Type} [Field k] {n : ℕ} (S : Fin n → Prop) [DecidablePred S] {d : Fin n → k} {P g κ κ' : Matrix (Fin n) (Fin n) k}
    (hP : P = diagonal fun i => if S i then 1 else 0) (hg : IsUnit g.det) (h : IsUnit κ.det) (h' : IsUnit κ'.det)
    (z : ∀ i j, κ' i j = 0 → κ i j = 0) (e : P * g * κ = κ' * diagonal d) :
    IsUnit ((P * g).submatrix (fun i : {i // S i} => i.1) fun i => i.1).det := by
  have a : ∀ i, ¬ S i → ∀ j, (κ * diagonal d⁻¹ * κ'⁻¹ : Matrix _ _ k) i j = 0 := fun i s j => (mul_apply ..).trans <| Finset.sum_eq_zero fun c _ => by
    have := congrFun₂ e i c
    rw [mul_assoc, hP, diagonal_mul, ite_eq_right s, zero_mul, mul_diagonal, eq_comm, mul_eq_zero] at this
    rw [mul_diagonal]
    rcases this with t | t
    · rw [z _ _ t, zero_mul, zero_mul]
    · rw [Pi.inv_apply, t, _root_.inv_zero, mul_zero, zero_mul]
  have b : P * g * (κ * diagonal d⁻¹ * κ'⁻¹) * P = P := by
    have : diagonal d * diagonal d⁻¹ * diagonal d = diagonal d := by
      simp only [diagonal_mul_diagonal]; congr; ext i; exact mul_inv_mul_cancel _
    rw [← mul_nonsing_inv_cancel_right (g * κ) (_ * P) (det_mul g κ ▸ hg.mul h), mul_assoc _ P, ← mul_assoc P, ← mul_assoc (P * g),
      ← mul_assoc (P * g), e, mul_assoc _ κ'⁻¹, nonsing_inv_mul_cancel_left _ _ h', mul_assoc κ', mul_assoc κ', this, ← e, mul_assoc P,
      mul_nonsing_inv_cancel_right _ _ (det_mul g κ ▸ hg.mul h)]
  refine isUnit_det_of_right_inverse (B := (κ * diagonal d⁻¹ * κ'⁻¹).submatrix (fun i : {i // S i} => i.1) fun i => i.1) (Matrix.ext fun i j => ?_)
  have c := congrFun₂ b i j
  generalize κ * diagonal d⁻¹ * κ'⁻¹ = M at a c
  generalize P * g = G at c
  rw [hP, mul_diagonal, ite_eq_left j.2, mul_one, mul_apply, ← Fintype.sum_subtype_add_sum_subtype S,
    Finset.sum_eq_zero (f := fun i : {i // ¬ S i} => _) fun b _ => by rw [a _ b.2, mul_zero], add_zero] at c
  refine c.trans ?_
  by_cases q : i = j
  · subst q; simp [i.2]
  · rw [one_apply_ne q, diagonal_apply_ne _ (Subtype.val_injective.ne q)]
theorem local_ring_matrix_comparison {W K : Type} [CommRing W] [IsLocalRing W] [CommRing K] {ι : W →+* K} (hι : Function.Injective ι) (σ : W →+* W) {n : ℕ}
    (S : Fin n → Prop) [DecidablePred S] {u : Fin n → W} {d : Fin n → K} {g κ : Matrix (Fin n) (Fin n) W} (u1 : ∀ i, S i → u i = 1)
    (u0 : ∀ i, ¬ S i → ¬ IsUnit (u i)) (hg : IsUnit g.det) (h : IsUnit κ.det)
    (e : (diagonal u * g * κ).map ι = (κ.map σ).map ι * diagonal d) :
    IsUnit ((diagonal u * g).submatrix (fun i : {i // S i} => i.1) fun i => i.1).det := by
  have h' : IsUnit (κ.map σ).det := σ.map_det κ ▸ h.map σ
  have D : ((κ.map σ)⁻¹ * (diagonal u * g * κ)).IsDiag := fun i j q => hι (by
    rw [← map_apply (f := ι), Matrix.map_mul, e, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ h', Matrix.map_one _ (map_zero ι) (map_one ι),
      one_mul, diagonal_apply_ne _ q, map_zero])
  let ρ := IsLocalRing.residue W
  have E := congrArg (·.map ρ) (mul_nonsing_inv_cancel_left _ (diagonal u * g * κ) h').symm
  rw [← D.diagonal_diag] at E
  simp only [Matrix.map_mul, diagonal_map (map_zero ρ)] at E
  refine isUnit_of_map_unit ρ _ ?_
  rw [RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map, Matrix.map_mul, diagonal_map (map_zero ρ)]
  refine exists_finite_span_of_integral_generators S (congrArg _ (funext fun i => ?_)) (ρ.map_det g ▸ hg.map ρ) (ρ.map_det κ ▸ h.map ρ) (ρ.map_det (κ.map σ) ▸ h'.map ρ) (fun i j z => ?_) E
  · split_ifs with s
    · rw [u1 i s, map_one]
    · exact (IsLocalRing.residue_eq_zero_iff _).2 (u0 i s)
  · exact (IsLocalRing.residue_eq_zero_iff _).2 fun t => (IsLocalRing.residue_eq_zero_iff _).1 z (t.map σ)

theorem rel_index_bound_and_finite_cover {G P : Type} [Group G] [Group P] (c : G →* P) (e0 e1 : P →* G) (h0 : ∀ x, e0 (c x) = x) (h1 : ∀ x, e1 (c x) = x)
    (K T : Subgroup G) (L : Subgroup P) (submodule_size_bound : ∀ x ∈ K, c x ∈ L) (eL : ∀ x ∈ L, e1 x ∈ K) (σ : G →* G) (extend_matrix_subspace : ∀ x, σ x ∈ K ↔ x ∈ K)
    (h_loc_15320 : ∀ x ∈ T, σ x ∈ T) {μ ν μ' η g g' k₁ k₂ k₀ k j : G} {U V : P} (s : σ μ = μ ∧ σ ν = ν ∧ σ μ' = μ') (cm : μ' * ν = ν * μ')
    (m : g ∈ K ∧ k₁ ∈ K ∧ k₂ ∈ K) (m₀ : k₀ ∈ K ∧ ν⁻¹ * k₀ * ν ∈ K) (mk : k ∈ K ∧ (ν * μ')⁻¹ * k * (ν * μ') ∈ K)
    (exists_uniform_theta_exponent : j ∈ K ∧ ν⁻¹ * j * ν ∈ K) (mU : U ∈ L ∧ (c ν)⁻¹ * U * c ν ∈ L) (mem_range_iff_mul_vec_eq : V ∈ L ∧ (c (ν * μ'))⁻¹ * V * c (ν * μ') ∈ L)
    (t : ν ∈ T ∧ μ' ∈ T ∧ e1 U ∈ T ∧ e1 V ∈ T) (inverse_matrix_relations : η = k₁ * ν * k₂) (decode_assignment : η⁻¹ * (g⁻¹ * μ) * σ η = g'⁻¹ * μ)
    (E2 : k₁⁻¹ * (g⁻¹ * μ) * σ k₁ = k₀ * σ k * μ' * σ j) (threshold_subspace_1 : e0 U = (j * k₀)⁻¹) (vanish_of_mul_vec_eq_zero : e0 V = k) :
    ∃ α ∈ L, ∃ β ∈ L, ∃ α' ∈ L, ∃ β' ∈ L, e0 α = 1 ∧ e0 β = 1 ∧ α' = (c η)⁻¹ * α * c η ∧ β' = (c (μ * η))⁻¹ * β * c (μ * η) ∧
      (∃ a b, α = c a * U * c b) ∧ (∃ a b, β = c a * V * c b) ∧ (∃ κ ∈ K, ∃ D ∈ T, μ⁻¹ * ((σ (e1 β))⁻¹ * g * e1 α) * κ = σ κ * D) ∧
      ∃ κ ∈ K, ∃ D ∈ T, μ⁻¹ * (g' * e1 α' * (e1 β')⁻¹) * κ = σ κ * D := by
  obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := s
  have eg : g = μ * σ k₁ * (k₀ * σ k * μ' * σ j)⁻¹ * k₁⁻¹ := by rw [← E2]; group
  have h_loc_561 : g' = μ * (η⁻¹ * (g⁻¹ * μ) * σ η)⁻¹ := by rw [decode_assignment]; group
  have y : μ * k₁ * j⁻¹ * μ'⁻¹ ∈ K := (extend_matrix_subspace _).1 (by
    convert mul_mem (mul_mem (mul_mem m.1 m.2.1) m₀.1) ((extend_matrix_subspace k).2 mk.1) using 1
    simp only [map_mul, map_inv, s1, mul_vec_eq_zero_of_det_ne_zero, eg]; group)
  have b' : (c (μ * η))⁻¹ * (c (μ * k₁ * j⁻¹ * μ'⁻¹ * k⁻¹) * V * c (μ * k₁ * j⁻¹ * μ'⁻¹)⁻¹) * c (μ * η) ∈ L := by
    convert mul_mem (mul_mem (submodule_size_bound _ (mul_mem (inv_mem (mul_mem exists_uniform_theta_exponent.2 m.2.2)) (inv_mem mk.2))) mem_range_iff_mul_vec_eq.2) (submodule_size_bound _ (mul_mem exists_uniform_theta_exponent.2 m.2.2)) using 1
    simp only [← cm, inverse_matrix_relations, map_mul, map_inv]; group
  have D := mul_mem (mul_mem (inv_mem t.2.1) (inv_mem (h_loc_15320 _ t.2.2.2))) t.2.2.1
  refine ⟨c (k₁ * k₀) * U * c (j * k₁⁻¹), mul_mem (mul_mem (submodule_size_bound _ (mul_mem m.2.1 m₀.1)) mU.1) (submodule_size_bound _ (mul_mem exists_uniform_theta_exponent.1 (inv_mem m.2.1))), _,
    mul_mem (mul_mem (submodule_size_bound _ (mul_mem y (inv_mem mk.1))) mem_range_iff_mul_vec_eq.1) (submodule_size_bound _ (inv_mem y)), _, ?_, _, b', ?_, ?_, rfl, rfl, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩,
    ⟨_, mul_mem m.2.1 (inv_mem exists_uniform_theta_exponent.1), _, D, ?_⟩, _, mul_mem (eL _ b') (inv_mem (mul_mem exists_uniform_theta_exponent.2 m.2.2)), _,
    mul_mem (mul_mem (inv_mem t.1) D) t.1, ?_⟩
  · convert mul_mem (mul_mem (submodule_size_bound _ (mul_mem (inv_mem m.2.2) m₀.2)) mU.2) (submodule_size_bound _ (mul_mem exists_uniform_theta_exponent.2 m.2.2)) using 1
    simp only [inverse_matrix_relations, map_mul, map_inv]; group
  · simp only [map_mul, map_inv, h0, threshold_subspace_1]; group
  · simp only [map_mul, map_inv, h0, vanish_of_mul_vec_eq_zero]; group
  · simp only [map_mul, map_inv, h1, s1, mul_vec_eq_zero_of_det_ne_zero, eg]; group
  · simp only [map_mul, map_inv, h1, s1, s2, mul_vec_eq_zero_of_det_ne_zero, h_loc_561, eg, inverse_matrix_relations]; group

section Core
open Polynomial
variable {n : ℕ} {R S R' S' : Type} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
abbrev FiniteEvaluationScheme (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
def lattice_span_locus_mono (f : R →+* S) : (FiniteEvaluationScheme n R)ˣ →* (FiniteEvaluationScheme n S)ˣ := Units.map f.mapMatrix.toMonoidHom
theorem map_unit_val (f : R →+* S) (x : (FiniteEvaluationScheme n R)ˣ) : (lattice_span_locus_mono f x).1 = x.1.map f := rfl
theorem local_number_field_estimate {f : R →+* S} {g : S →+* S'} {f' : R →+* R'} {g' : R' →+* S'} (e : g.comp f = g'.comp f') (x : FiniteEvaluationScheme n R) :
    (x.map f).map g = (x.map f').map g' := Matrix.ext fun i j => RingHom.congr_fun e (x i j)
theorem map_map_congr {f : R →+* S} {g : S →+* S'} {f' : R →+* R'} {g' : R' →+* S'} (e : g.comp f = g'.comp f') (x : (FiniteEvaluationScheme n R)ˣ) :
    lattice_span_locus_mono g (lattice_span_locus_mono f x) = lattice_span_locus_mono g' (lattice_span_locus_mono f' x) := Units.ext (local_number_field_estimate e x.1)
theorem eval_map_constant (a : R) (x : (FiniteEvaluationScheme n R)ˣ) : lattice_span_locus_mono (evalRingHom a) (lattice_span_locus_mono C x) = x := Units.ext (Matrix.ext fun _ _ => eval_C)
theorem specialized_ratio_sq (ι : R →+* S) (a : R) : (evalRingHom (ι a)).comp (mapRingHom ι) = ι.comp (evalRingHom a) :=
  Polynomial.ringHom_ext (by simp) (by simp)
theorem map_sum_smul_matrix (f : R →+* S) (a : R) (x : FiniteEvaluationScheme n R) : (a • x).map f = f a • x.map f := Matrix.ext fun _ _ => map_mul f _ _
def integral_matrix_polynomial_bound (d : ℕ) (x : FiniteEvaluationScheme n R[X]) : Prop := ∀ i j, (x i j).natDegree ≤ d
theorem integral_matrix_polynomial_bound.coefficient_bound_of_algebraic_independence {d} {x : FiniteEvaluationScheme n R[X]} (a : integral_matrix_polynomial_bound d x) (i j) : ideal_tuple_condition d (x.map (sec_103 R) i j) := series_condition_iff_nat_degree_le.2 (a i j)
theorem integral_matrix_polynomial_bound.mul {d d'} {x y : FiniteEvaluationScheme n R[X]} (a : integral_matrix_polynomial_bound d x) (b : integral_matrix_polynomial_bound d' y) : integral_matrix_polynomial_bound (d + d') (x * y) := fun i j =>
  series_condition_iff_nat_degree_le.1 (congrFun₂ (Matrix.map_mul (L := x) (M := y) (f := sec_103 R)) i j ▸ total_degree_mul_le_of_add_le a.coefficient_bound_of_algebraic_independence b.coefficient_bound_of_algebraic_independence i j :)
theorem integral_bound_constant_map (x : FiniteEvaluationScheme n R) : integral_matrix_polynomial_bound 0 (x.map C) := fun _ _ => (natDegree_C _).le
theorem integral_matrix_polynomial_bound.block_mem_lie_algebra_iff {d} {x : (FiniteEvaluationScheme n R[X])ˣ} (h : integral_matrix_polynomial_bound d x.1) (a b : (FiniteEvaluationScheme n R)ˣ) : integral_matrix_polynomial_bound d (lattice_span_locus_mono C a * x * lattice_span_locus_mono C b).1 := by
  simpa [map_unit_val] using ((integral_bound_constant_map a.1).mul h).mul (integral_bound_constant_map b.1)
theorem integral_matrix_polynomial_bound.exi_104 [IsDomain R] {d} {x : (FiniteEvaluationScheme n R[X])ˣ} (h : integral_matrix_polynomial_bound d x.1) : integral_matrix_polynomial_bound (n * d) x⁻¹.1 := fun i j => by
  obtain ⟨r, -, e⟩ := Polynomial.isUnit_iff.1 (isUnits_det_units x).ringInverse
  rw [coe_units_inv, inv_def, Matrix.smul_apply, ← e]
  exact (natDegree_C_mul_le _ _).trans (series_condition_iff_nat_degree_le.1 (congrFun₂ ((sec_103 R).map_adjugate x.1) i j ▸ ideal_tuple_adjugate h.coefficient_bound_of_algebraic_independence i j :))
theorem integral_matrix_polynomial_bound.reindex_bounded_family {ι : R →+* S} (hι : Function.Injective ι) {d} {x : (FiniteEvaluationScheme n R[X])ˣ} (h : integral_matrix_polynomial_bound d (lattice_span_locus_mono (mapRingHom ι) x).1) : integral_matrix_polynomial_bound d x.1 :=
  fun i j => (natDegree_map_eq_of_injective hι _).ge.trans (h i j)

variable {W K : Type} [CommRing W] [Field K] {ι : W →+* K} (hι : Function.Injective ι)
include hι
theorem constant_coeff_matrix_eq_one {a : (FiniteEvaluationScheme n W[X])ˣ} (h : lattice_span_locus_mono (evalRingHom 0) (lattice_span_locus_mono (mapRingHom ι) a) = 1) :
    (a.1.map (sec_103 W)).map MvPowerSeries.constantCoeff = 1 := Matrix.map_injective hι (by
  have := congrArg Units.val ((map_map_congr (specialized_ratio_sq ι 0) a).symm.trans (map_zero ι ▸ h))
  rw [← constant_coeff_comp_automorphy_factor] at this
  exact this.trans (Matrix.map_one _ (map_zero ι) (map_one ι)).symm)
theorem affine_relation_arithmetic_action {a a' : (FiniteEvaluationScheme n W[X])ˣ} {ξ : (FiniteEvaluationScheme n K)ˣ} {x : FiniteEvaluationScheme n W} {s : K} (e : x.map ι = s • ξ⁻¹.1)
    (h : lattice_span_locus_mono (mapRingHom ι) a' = (lattice_span_locus_mono C ξ)⁻¹ * lattice_span_locus_mono (mapRingHom ι) a * lattice_span_locus_mono C ξ) :
    a'.1.map (sec_103 W) * x.map MvPowerSeries.C = x.map MvPowerSeries.C * a.1.map (sec_103 W) := by
  have : a'.1 * x.map C = x.map C * a.1 := Matrix.map_injective (f := mapRingHom ι) (Polynomial.map_injective ι hι) (by
    have h := congrArg Units.val (mul_inv_eq_iff_eq_mul.2 h)
    rw [← map_inv] at h
    simp only [Matrix.map_mul]
    rw [local_number_field_estimate (f' := ι) (g' := C) (RingHom.ext fun _ => map_C ι), e, map_sum_smul_matrix, mul_smul_comm, smul_mul_assoc]
    exact congrArg _ h)
  simpa only [Matrix.map_mul, Matrix.map_map, Function.comp_def, map_constant_power_series] using congrArg (·.map (sec_103 W)) this
variable [IsLocalRing W] {σ₀ : W →+* W} {σ : K →+* K} (hσ : σ.comp ι = ι.comp σ₀) {p : ℕ} (hp : ¬ IsUnit (p : W))
  (Q : Fin n → Prop) [DecidablePred Q] {u : Fin n → W} (u1 : ∀ i, Q i → u i = 1) (u0 : ∀ i, ¬ Q i → ¬ IsUnit (u i))
  {μ : (FiniteEvaluationScheme n K)ˣ} (hμ : (diagonal u).map ι = (p : K) • μ⁻¹.1)
include hσ hp u1 u0 hμ
theorem power_series_lift_of_generators {x : (FiniteEvaluationScheme n W[X])ˣ} {κ : (FiniteEvaluationScheme n W)ˣ} {D : (FiniteEvaluationScheme n K)ˣ} (hD : ∃ d, D.1 = diagonal d)
    (e : μ⁻¹ * lattice_span_locus_mono ι (lattice_span_locus_mono (evalRingHom 1) x) * lattice_span_locus_mono ι κ = lattice_span_locus_mono σ (lattice_span_locus_mono ι κ) * D) : ¬ (p : MvPowerSeries (Fin 1) W) ∣
      (((diagonal u).map MvPowerSeries.C * x.1.map (sec_103 W) : FiniteEvaluationScheme n _).submatrix (fun i : {i // Q i} => i.1) fun i => i.1).det := fun h => by
  obtain ⟨d, hD⟩ := hD
  refine hp (isUnit_of_dvd_unit ?_ (local_ring_matrix_comparison hι σ₀ Q (d := (p : K) • d) u1 u0 (isUnits_det_units (lattice_span_locus_mono (evalRingHom 1) x)) (isUnits_det_units κ) ?_))
  · have := dvd_eval_one_of_dvd_automorphy_factor (a := (p : W)) (q := (((diagonal u).map C * x.1).submatrix (fun i : {i // Q i} => i.1) fun i => i.1).det) (by
      simpa only [map_natCast, RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map, Matrix.map_mul, Matrix.map_map, Function.comp_def,
        map_constant_power_series] using h)
    rw [← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map, Matrix.map_mul] at this
    convert this using 4
    exacts [Matrix.ext fun _ _ => eval_C.symm, rfl]
  · rw [Matrix.map_mul, Matrix.map_mul, hμ, diagonal_smul, ← hD, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, ← local_number_field_estimate hσ]
    exact congrArg (fun z : (FiniteEvaluationScheme n K)ˣ => (p : K) • z.1) e
theorem exists_quartic_duplication_matrix {φ : MvPowerSeries (Fin 1) W →+* MvPowerSeries (Fin 1) W} (hφ : φ.comp (sec_103 W) = (sec_103 W).comp (zero_free_polydisc_iff_ring_bifiltration p σ₀))
    (𝒜 : FiniteEvaluationScheme n (MvPowerSeries (Fin 1) W) → Prop) (𝒦 T : Subgroup (FiniteEvaluationScheme n K)ˣ) (L : Subgroup (FiniteEvaluationScheme n K[X])ˣ)
    (h_loc_24946 : ∀ x ∈ 𝒦, ∃ y, lattice_span_locus_mono ι y = x) (lL : ∀ x ∈ L, ∃ y, 𝒜 (y.1.map (sec_103 W)) ∧ lattice_span_locus_mono (mapRingHom ι) y = x) (h_le_7708 : ∀ x ∈ T, ∃ d, x.1 = diagonal d)
    (submodule_size_bound : ∀ x ∈ 𝒦, lattice_span_locus_mono C x ∈ L) (eL : ∀ x ∈ L, lattice_span_locus_mono (evalRingHom 1) x ∈ 𝒦) (extend_matrix_subspace : ∀ x, lattice_span_locus_mono σ x ∈ 𝒦 ↔ x ∈ 𝒦) (h_loc_15320 : ∀ x ∈ T, lattice_span_locus_mono σ x ∈ T)
    {ν μ' η k₁ k₂ k₀ k j : (FiniteEvaluationScheme n K)ˣ} {g g' : (FiniteEvaluationScheme n W)ˣ} {U V : (FiniteEvaluationScheme n K[X])ˣ} {γ : FiniteEvaluationScheme n W} {z : K} {c : ℕ} (hγ : γ.map ι = z • η⁻¹.1)
    (s : lattice_span_locus_mono σ μ = μ ∧ lattice_span_locus_mono σ ν = ν ∧ lattice_span_locus_mono σ μ' = μ') (cm : μ' * ν = ν * μ')
    (m : lattice_span_locus_mono ι g ∈ 𝒦 ∧ k₁ ∈ 𝒦 ∧ k₂ ∈ 𝒦) (m₀ : k₀ ∈ 𝒦 ∧ ν⁻¹ * k₀ * ν ∈ 𝒦) (mk : k ∈ 𝒦 ∧ (ν * μ')⁻¹ * k * (ν * μ') ∈ 𝒦)
    (exists_uniform_theta_exponent : j ∈ 𝒦 ∧ ν⁻¹ * j * ν ∈ 𝒦) (mU : U ∈ L ∧ (lattice_span_locus_mono C ν)⁻¹ * U * lattice_span_locus_mono C ν ∈ L) (mem_range_iff_mul_vec_eq : V ∈ L ∧ (lattice_span_locus_mono C (ν * μ'))⁻¹ * V * lattice_span_locus_mono C (ν * μ') ∈ L)
    (t : ν ∈ T ∧ μ' ∈ T ∧ lattice_span_locus_mono (evalRingHom 1) U ∈ T ∧ lattice_span_locus_mono (evalRingHom 1) V ∈ T) (inverse_matrix_relations : η = k₁ * ν * k₂)
    (decode_assignment : η⁻¹ * ((lattice_span_locus_mono ι g)⁻¹ * μ) * lattice_span_locus_mono σ η = (lattice_span_locus_mono ι g')⁻¹ * μ) (E2 : k₁⁻¹ * ((lattice_span_locus_mono ι g)⁻¹ * μ) * lattice_span_locus_mono σ k₁ = k₀ * lattice_span_locus_mono σ k * μ' * lattice_span_locus_mono σ j)
    (threshold_subspace_1 : lattice_span_locus_mono (evalRingHom 0) U = (j * k₀)⁻¹) (vanish_of_mul_vec_eq_zero : lattice_span_locus_mono (evalRingHom 0) V = k) (matrix_relation_complexity_bound : integral_matrix_polynomial_bound c U.1) (double_variable_polynomial : integral_matrix_polynomial_bound c V.1)
    {Δ : FiniteEvaluationScheme n (MvPowerSeries (Fin 1) W)} (hΔ : (diagonal u).map MvPowerSeries.C = Δ) :
    ∃ α α' β β' G G' : FiniteEvaluationScheme n (MvPowerSeries (Fin 1) W), (∀ x ∈ ({α, α', β, β'} : Set _), 𝒜 x ∧ x.map MvPowerSeries.constantCoeff = 1) ∧
      α' * γ.map MvPowerSeries.C = γ.map MvPowerSeries.C * α ∧ β' * (γ.map MvPowerSeries.C * Δ) = γ.map MvPowerSeries.C * Δ * β ∧
      G = Δ * ((β.map φ)⁻¹ * g.1.map MvPowerSeries.C * α) ∧ G' * β' = (diagonal u * g'.1).map MvPowerSeries.C * α' ∧
      (¬ (p : MvPowerSeries (Fin 1) W) ∣ (G.submatrix (fun i : {i // Q i} => i.1) fun i => i.1).det) ∧
      (¬ (p : MvPowerSeries (Fin 1) W) ∣ (G'.submatrix (fun i : {i // Q i} => i.1) fun i => i.1).det) ∧
      (∀ i j, ideal_tuple_condition (n * c * p + c) (G i j)) ∧ ∀ i j, ideal_tuple_condition c ((β' * γ.map MvPowerSeries.C : FiniteEvaluationScheme n _) i j) := by
  obtain ⟨α, a1, β, evr_100, α', a2, β', blm_100, a3, def_100, le_one_sub_inv_mul, par_102, ⟨x1, deformed_anticommutator, iterate_two_pow_le_ack⟩, ⟨mixed_anticommutator_eq_scaled_delta, y2, auxiliary_height_bound⟩, ⟨κ, shifted_commutator_sandwich_eq_zero, D, d1, h1⟩, κ', mul_106, D', d2, h2⟩ :=
    rel_index_bound_and_finite_cover (lattice_span_locus_mono C) _ _ (eval_map_constant 0) (eval_map_constant 1) 𝒦 T L submodule_size_bound eL (lattice_span_locus_mono σ) extend_matrix_subspace h_loc_15320 s cm m m₀ mk exists_uniform_theta_exponent mU mem_range_iff_mul_vec_eq t inverse_matrix_relations decode_assignment E2 threshold_subspace_1 vanish_of_mul_vec_eq_zero
  obtain ⟨α, iterate_ack_le_higher_ack, rfl⟩ := lL _ a1
  obtain ⟨β, ideal_polynomial_data, rfl⟩ := lL _ evr_100
  obtain ⟨α', a7, rfl⟩ := lL _ a2
  obtain ⟨β', hlo_149, rfl⟩ := lL _ blm_100
  obtain ⟨κ, rfl⟩ := h_loc_24946 _ shifted_commutator_sandwich_eq_zero
  obtain ⟨κ', rfl⟩ := h_loc_24946 _ mul_106
  subst hΔ
  have q : ∀ x : (FiniteEvaluationScheme n W[X])ˣ, lattice_span_locus_mono (evalRingHom 1) (lattice_span_locus_mono (mapRingHom ι) x) = lattice_span_locus_mono ι (lattice_span_locus_mono (evalRingHom 1) x) := map_one ι ▸ map_map_congr (specialized_ratio_sq ι 1)
  have r : ∀ x : FiniteEvaluationScheme n W, (x.map C).map (sec_103 W) = x.map MvPowerSeries.C := fun _ => Matrix.ext fun _ _ => map_constant_power_series _
  have polynomial_matrix_data_1 := (auxiliary_height_bound ▸ double_variable_polynomial.block_mem_lie_algebra_iff mixed_anticommutator_eq_scaled_delta y2 :)
  refine ⟨α.1.map (sec_103 W), α'.1.map (sec_103 W), β.1.map (sec_103 W), β'.1.map (sec_103 W), _, _, ?_, affine_relation_arithmetic_action hι hγ le_one_sub_inv_mul, ?_, ?_, ?_,
    power_series_lift_of_generators hι hσ hp Q u1 u0 hμ (x := (lattice_span_locus_mono (zero_free_polydisc_iff_ring_bifiltration p σ₀) β)⁻¹ * lattice_span_locus_mono C g * α) (κ := κ) (h_le_7708 _ d1) ?_,
    power_series_lift_of_generators hι hσ hp Q u1 u0 hμ (x := lattice_span_locus_mono C g' * α' * β'⁻¹) (κ := κ') (h_le_7708 _ d2) ?_, ?_, ?_⟩
  · rintro _ (rfl | rfl | rfl | rfl)
    exacts [⟨iterate_ack_le_higher_ack, constant_coeff_matrix_eq_one hι a3⟩, ⟨a7, constant_coeff_matrix_eq_one hι (by simp [le_one_sub_inv_mul, a3])⟩, ⟨ideal_polynomial_data, constant_coeff_matrix_eq_one hι def_100⟩, ⟨hlo_149, constant_coeff_matrix_eq_one hι (by simp [par_102, def_100])⟩]
  · rw [← Matrix.map_mul]
    exact affine_relation_arithmetic_action hι (s := z * p) (by rw [Matrix.map_mul, hγ, hμ, smul_mul_smul_comm, _root_.mul_inv_rev, Units.val_mul]) par_102
  · rw [local_number_field_estimate hφ, ← r g, ← map_unit_val, ← map_unit_val, ← map_unit_val, ← coe_units_inv, map_mul, map_mul, map_inv]; rfl
  · rw [mul_assoc, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul, Matrix.map_mul, map_unit_val, r, Matrix.map_mul, mul_assoc]
  · simpa only [map_mul, map_inv, eval_map_constant, q, map_map_congr (eval_one_commutes_translation p σ₀), map_map_congr hσ] using h1
  · simpa only [map_mul, map_inv, eval_map_constant, q] using h2
  · rw [← r, ← Matrix.map_mul, ← map_inv]
    have := (integral_bound_constant_map (diagonal u)).mul ((integral_matrix_polynomial_bound.mul (x := (lattice_span_locus_mono (zero_free_polydisc_iff_ring_bifiltration p σ₀) β⁻¹).1) (fun i j => (substitution_degree_bound_2 p σ₀ _).trans
      (Nat.mul_le_mul_right p (integral_matrix_polynomial_bound.reindex_bounded_family hι (map_inv (lattice_span_locus_mono (mapRingHom ι)) β ▸ polynomial_matrix_data_1.exi_104) i j))) (integral_bound_constant_map g.1)).mul (integral_matrix_polynomial_bound.reindex_bounded_family hι (iterate_two_pow_le_ack ▸ matrix_relation_complexity_bound.block_mem_lie_algebra_iff x1 deformed_anticommutator)))
    rw [zero_add] at this
    exact this.coefficient_bound_of_algebraic_independence
  · rw [← r, ← Matrix.map_mul]
    exact ((integral_matrix_polynomial_bound.reindex_bounded_family hι (by rw [par_102, ← map_inv]; exact polynomial_matrix_data_1.block_mem_lie_algebra_iff _ _)).mul (integral_bound_constant_map γ)).coefficient_bound_of_algebraic_independence
end Core

section linear_system_solution_quot_size_bound
variable {S O : Type} [CommRing S] [CommRing O] (ι : S →+* O) {n : ℕ}
theorem val {p : ℕ} (sat : ∀ a, (p : O) ∣ ι a → (p : S) ∣ a) (r : IsRegular (p : O)) (hp : ¬ IsUnit (p : O)) {δ : S} {k : ℕ}
    (h : ι δ ∣ p ^ k) : ∃ (a : ℕ) (s : S), δ = p ^ a * s ∧ ¬ (p : S) ∣ s ∧ ∀ y, ι δ * (p * y) ∈ ι.range → ι s * y ∈ ι.range := by
  classical
  have q : ∀ (a : ℕ) (y : O), p ^ a * y ∈ ι.range → y ∈ ι.range := fun a => by
    induction a with
    | zero => simp
    | succ a ih =>
      rintro y ⟨v, e⟩
      rw [pow_succ', mul_assoc] at e
      obtain ⟨v, rfl⟩ := sat v ⟨_, e⟩
      exact ih y ⟨v, r.left (by simpa using e)⟩
  have ex : ∃ a, ¬ (p : S) ^ (a + 1) ∣ δ := ⟨k, fun e => hp (isUnit_of_dvd_one (by
    obtain ⟨v, e⟩ := (map_dvd ι e).trans h
    exact ⟨v, (r.pow k).left (by simpa [pow_succ, mul_assoc] using e)⟩))⟩
  obtain ⟨s, e⟩ : (p : S) ^ Nat.find ex ∣ δ := by
    rcases h : Nat.find ex with _ | a
    · simp
    · exact not_not.1 (Nat.find_min ex (by omega))
  refine ⟨_, s, e, fun t => Nat.find_spec ex (by rw [pow_succ]; exact (mul_dvd_mul_left _ t).trans e.symm.dvd), fun y t => q (Nat.find ex + 1) _ ?_⟩
  generalize Nat.find ex = a at e
  convert t using 1
  rw [e, map_mul, map_pow, map_natCast]; ring
theorem idempotent_lift_bound {P A : Matrix (Fin n) (Fin n) S} {h : Fin n → S} {P' E f : Matrix (Fin n) (Fin n) O} {z : Fin n → O} {d : O} (hP : P.map ι = P')
    (PP : P' * P' = P') (idempotent_component_hom : E * P' = P') (h_loc_18442 : E *ᵥ (ι ∘ h) = ι ∘ h + -z) (compatible_residue_maps : P' *ᵥ z = z) (bilinear_indexed_matrix : P' *ᵥ (ι ∘ h) = 0)
    (k : P' * (A.map ι * E) * P' = P' * (A.map ι * E)) (kf : A.map ι * E * f = d • 1) :
    ι (P * A * P + (1 - P)).det ∣ d ^ n ∧ ∀ i, ι (P * A * P + (1 - P)).det * z i ∈ ι.range := by
  have k' : P' * A.map ι * P' = P' * (A.map ι * E) := by rw [← k, ← mul_assoc, mul_assoc _ E, idempotent_component_hom]
  have c : (P * A * P + (1 - P)).map ι = P' * A.map ι * P' + (1 - P') := by
    rw [← hP]; simp only [← RingHom.mapMatrix_apply, map_add, map_sub, map_mul, map_one]
  constructor
  · refine ⟨(P' * f * P' + d • (1 - P')).det, ?_⟩
    rw [RingHom.map_det, ← det_mul, RingHom.mapMatrix_apply, c, show d ^ n = (d • (1 : Matrix (Fin n) (Fin n) O)).det by simp]
    congr
    simp only [add_mul, mul_add, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, ← mul_assoc, PP, mul_assoc _ P' P']
    rw [k', mul_assoc P', kf]
    simp [smul_sub, PP]
  · intro i
    have e : (P * A * P + (1 - P)).map ι *ᵥ z = (P * A).map ι *ᵥ (ι ∘ h) := by
      have := congrArg (· *ᵥ (ι ∘ h)) k
      simp only [← mulVec_mulVec, bilinear_indexed_matrix, h_loc_18442, mulVec_zero, mulVec_add, mulVec_neg] at this
      rw [c, Matrix.map_mul, hP]
      simp only [add_mulVec, sub_mulVec, ← mulVec_mulVec, compatible_residue_maps, one_mulVec, sub_self, add_zero]
      exact (add_neg_eq_zero.1 this.symm).symm
    generalize P * A * P + (1 - P) = B at e
    refine ⟨((B.adjugate * (P * A)) *ᵥ h) i, ?_⟩
    rw [ι.map_mulVec, Matrix.map_mul, ← mulVec_mulVec, ← e, mulVec_mulVec, ← Matrix.map_mul, adjugate_mul, map_sum_smul_matrix,
      Matrix.map_one _ (map_zero ι) (map_one ι), smul_mulVec, one_mulVec]
    rfl
end linear_system_solution_quot_size_bound

section laurent_arithmetic_geometry_condition
variable {W : Type} [CommRing W] {n p : ℕ}
theorem is_unit_of_not_mem_maximal {I : Ideal W} (m : I.IsMaximal) (j : I ≤ Ideal.jacobson ⊥) {a : W} (h : a ∉ I) : IsUnit a := by
  obtain ⟨y, i, b, e⟩ := m.exists_inv h
  exact isUnit_of_mul_isUnit_right (x := y) (by convert Ideal.mem_jacobson_bot.1 (j b) (-1) using 1; linear_combination e)
theorem ideal_tuple_det_bound {d : ℕ} (P : FiniteEvaluationScheme n W) {P' A : FiniteEvaluationScheme n (MvPowerSeries (Fin 1) W)} (e : P.map MvPowerSeries.C = P') (h : ∀ i j, ideal_tuple_condition d (A i j)) :
    ideal_tuple_condition (n * d) (P' * A * P' + (1 - P')).det := total_degree_det_le fun i j => by
  have a : ∀ i j, ideal_tuple_condition 0 (P' i j) := fun i j => e ▸ ideal_tuple_constant_of_degree_le _
  have b : 1 - P' = (1 - P).map MvPowerSeries.C := by rw [← e]; simp only [← RingHom.mapMatrix_apply, map_sub, map_one]
  exact ((total_degree_mul_le_of_add_le (total_degree_mul_le_of_add_le a h) a i j).mono (by omega)).add (b ▸ ideal_tuple_constant_of_degree_le _)
theorem index_le_of_coeff_not_dvd (r : IsRegular (p : W)) {D a j : ℕ} {s : MvPowerSeries (Fin 1) W} (h : ideal_tuple_condition D ((p : MvPowerSeries (Fin 1) W) ^ a * s))
    (k : ¬ (p : W) ∣ MvPowerSeries.coeff (Finsupp.single 0 j) s) : j ≤ D := not_lt.1 fun c => k (by
  have := projective_degree_iff_ratios_mem.1 h (Finsupp.single 0 j) (by simpa using c)
  rw [← map_natCast MvPowerSeries.C, ← map_pow, MvPowerSeries.coeff_C_mul, (r.pow a).left.mul_left_eq_zero_iff] at this
  exact this ▸ dvd_zero _)
theorem power_series_evaluation_compatibility {σ : W →+* W} {φ : MvPowerSeries (Fin 1) W →+* MvPowerSeries (Fin 1) W} (e : φ.comp (sec_103 W) = (sec_103 W).comp (zero_free_polydisc_iff_ring_bifiltration p σ)) (h : 2 ≤ p)
    {c : ℕ} {G Γ : FiniteEvaluationScheme n (MvPowerSeries (Fin 1) W)} (I : ℕ → FiniteEvaluationScheme n (MvPowerSeries (Fin 1) W)) (h0 : I 0 = 1) (hs : ∀ N, I (N + 1) = (I N).map φ * G)
    (a : ∀ i j, ideal_tuple_condition (c * p) (G i j)) (b : ∀ i j, ideal_tuple_condition c (Γ i j)) (N : ℕ) (i j) : ideal_tuple_condition (3 * c * p ^ N) ((Γ.map (φ ^ N :) * I N : FiniteEvaluationScheme n _) i j) := by
  obtain ⟨D, d, t⟩ : ∃ D, D + 2 * c ≤ 2 * c * p ^ N ∧ ∀ i j, ideal_tuple_condition D (I N i j) := by
    induction N with
    | zero => exact ⟨0, by simp, fun i j => by
        rw [h0, ← Matrix.map_one _ (map_zero MvPowerSeries.C) (map_one MvPowerSeries.C)]; exact ideal_tuple_constant_of_degree_le _⟩
    | succ N ih =>
      obtain ⟨D, d, t⟩ := ih
      exact ⟨D * p + c * p, by rw [pow_succ]; nlinarith [Nat.mul_le_mul_right p d, Nat.mul_le_mul_left c h],
        hs N ▸ total_degree_mul_le_of_add_le (fun i j => by simpa using (t i j).exists_fraction_of_adjoin_eq e 1) a⟩
  exact (total_degree_mul_le_of_add_le (M := Γ.map (φ ^ N :)) (fun i j => (b i j).exists_fraction_of_adjoin_eq e N) t i j).mono (by nlinarith)
theorem pow_comp_of_intertwining {A B : Type} [CommRing A] [CommRing B] {φ : A →+* A} {ψ : B →+* B} {τ : A →+* B} (e : ψ.comp τ = τ.comp φ) (N : ℕ) :
    (ψ ^ N).comp τ = τ.comp (φ ^ N) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [pow_succ, pow_succ, RingHom.mul_def, RingHom.mul_def, RingHom.comp_assoc, e, ← RingHom.comp_assoc, ih, RingHom.comp_assoc]
theorem det_dvd_delta {M M' : FiniteEvaluationScheme n W} {k : ℕ} (e : M * M' = (p : W) ^ k • 1) : M.det ^ n ∣ (p : W) ^ (k * n * n) := by
  rw [pow_mul, pow_mul]
  exact pow_dvd_pow_of_dvd ⟨M'.det, by rw [← det_mul, e]; simp⟩ n
theorem is_unit_factorial_of_lt_prime_1 [IsLocalRing W] (hp : p.Prime) (h : ¬ IsUnit (p : W)) {c : ℕ} (hc : c < p) : IsUnit (c.factorial : W) := by
  obtain ⟨a, b, e⟩ := (Nat.isCoprime_iff_coprime.2 (hp.coprime_factorial_of_lt hc)).map (Int.castRingHom W)
  refine isUnit_of_mul_isUnit_right (x := b) ?_
  simpa using (IsLocalRing.isUnit_or_isUnit_of_add_one e).resolve_left fun t => h (by simpa using isUnit_of_mul_isUnit_right t)
end laurent_arithmetic_geometry_condition

end finite_scale_index.RankedValueSpace.MatrixPolynomial_1
