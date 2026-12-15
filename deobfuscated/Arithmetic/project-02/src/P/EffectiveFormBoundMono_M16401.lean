module
public import P.Sized_M66245

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Field
open AbcStatement_1 NumberField Height MvPolynomial Module
open Fintype (card)

section Bounds
variable {G : ℕ → ℕ}

private theorem prime_power_window_bounds_1 (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem maj_100 (hG : Num_100 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (hG.1.iterate i hb).trans (Function.monotone_iterate_of_id_le (prime_power_window_bounds_1 hG) hij b')

private theorem iterate_le_lift_1 {G' : ℕ → ℕ} (h : Lift G G') {k : ℕ} (hk : k ≤ 99) (b : ℕ) :
    G^[k] b ≤ G' b :=
  (maj_100 h.1 hk le_rfl).trans (h.2 b)

private theorem add_le_prime_window (hG : Num_100 G) {x y m : ℕ} (hx : x ≤ m) (hy : y ≤ m) :
    x + y ≤ G m := by
  have : x + y ≤ (m + 2) ^ 2 := by nlinarith
  exact this.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 m))

private theorem sq_add_le_window (hG : Num_100 G) (g : ℕ) : g * g + g ≤ G g := by
  have : g * g + g ≤ (g + 2) ^ 2 := by nlinarith
  exact this.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g))

private theorem add_pow_le_window (hG : Num_100 G) {g a b : ℕ} (ha : a ≤ g) (hb : b ≤ g) :
    a + b ^ a ≤ G g := by
  have h1 : b ^ a ≤ (g + 2) ^ g :=
    (Nat.pow_le_pow_left (by omega) a).trans (Nat.pow_le_pow_right (by omega) ha)
  have h2 : a ≤ (g + 2) ^ g :=
    (ha.trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by omega) g)
  calc a + b ^ a ≤ 2 * (g + 2) ^ g := by omega
    _ ≤ (g + 2) ^ 2 * (g + 2) ^ g := Nat.mul_le_mul_right _ (by nlinarith)
    _ = (g + 2) ^ (g + 2) := by ring
    _ ≤ G g := hG.2 g

end Bounds

section CommonModulusApproximation_1

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {a : K} {g g' : ℕ} (h : g ≤ g')
    (ha : Alg_102 g y a) : Alg_102 g' y a :=
  let ⟨H, h0, hb, hz⟩ := ha
  ⟨H, h0, effective_form_bound_mono h hb, hz⟩

private theorem sized_mono {g g' : ℕ} (h : g ≤ g') {X : FieldWithFinitelyGeneratedSubfield} {τ γ ι : Type} [Fintype τ]
    [Fintype γ] [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hs : Sized_1 g X y c w) :
    Sized_1 g' X y c w :=
  ⟨hs.indep, hs.base, hs.top, hs.card_le.trans h, fun j => alg_111 h (hs.size.1 j),
    fun l => alg_111 h (hs.size.2.1 l), fun i => alg_111 h (hs.size.2.2 i)⟩

private theorem specialises_comp {τ κ K F : Type} [CommRing K] [CommRing F] {w : τ → K} {w' : τ → F}
    (h : Specialises_1 w w') (f : κ → τ) : Specialises_1 (w ∘ f) (w' ∘ f) := fun P hP => by
  rw [← aeval_rename] at hP ⊢
  exact h _ hP

private theorem map_aeval_int {R S ι : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : ι → R)
    (P : MvPolynomial ι ℤ) : f (aeval x P) = aeval (f ∘ x) P :=
  DFunLike.congr_fun (MvPolynomial.comp_aeval (f := x) f.toIntAlgHom) P

private theorem det_eval_jacobian {σ ν R : Type} [Fintype ν] [DecidableEq ν] [CommRing R]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → R) :
    (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det =
      aeval x (Matrix.of fun i j => pderiv (.inr j) (ρ i)).det := by
  rw [AlgHom.map_det]
  rfl

end CommonModulusApproximation_1

section Point
variable {K F : Type} [Field K] [Field F]

private lemma val_eq_hom_of_mem (z : FieldValuedPoint K F) {a : K} (ha : a ∈ z.A) : z.val a = z.φ ⟨a, ha⟩ := by
  unfold FieldValuedPoint.val
  simp [ha]

private lemma place_val_zero (z : FieldValuedPoint K F) : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z (zero_mem z.A)]
  exact map_zero z.φ

private lemma val_100 (z : FieldValuedPoint K F) : z.val 1 = 1 := by
  rw [val_eq_hom_of_mem z (one_mem z.A)]
  exact map_one z.φ

private lemma val_int_cast (z : FieldValuedPoint K F) (m : ℤ) : z.val (m : K) = m := by
  rw [val_eq_hom_of_mem z (intCast_mem z.A m)]
  have : (⟨(m : K), intCast_mem z.A m⟩ : z.A) = (m : z.A) := Subtype.ext (by simp)
  rw [this, map_intCast]

private lemma has_value_at_add (z : FieldValuedPoint K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a + b) = z.val a + z.val b := by
  rw [val_eq_hom_of_mem z (add_mem ha hb), val_eq_hom_of_mem z ha, val_eq_hom_of_mem z hb, ← map_add]
  rfl

private lemma residue_congr_mul (z : FieldValuedPoint K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [val_eq_hom_of_mem z (mul_mem ha hb), val_eq_hom_of_mem z ha, val_eq_hom_of_mem z hb, ← map_mul]
  rfl

private lemma map_inv_of_mem (z : FieldValuedPoint K F) {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) :
    z.val a⁻¹ = (z.val a)⁻¹ := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp [place_val_zero]
  · refine eq_inv_of_mul_eq_one_right ?_
    rw [← residue_congr_mul z ha ha', mul_inv_cancel₀ h0, val_100]

private lemma place_val_linear_combination (z : FieldValuedPoint K F) {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    (∑ i ∈ s, f i) ∈ z.A ∧ z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [place_val_zero, zero_mem]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem (hf a) ih.1, by rw [has_value_at_add z (hf a) ih.1, ih.2]⟩

private lemma place_aeval (z : FieldValuedPoint K F) {σ : Type} (w : σ → K) (hw : ∀ i, w i ∈ z.A)
    (P : MvPolynomial σ ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun i => z.val (w i)) P := by
  induction P using MvPolynomial.induction_on with
  | C m =>
    rw [aeval_C, aeval_C]
    simp only [algebraMap_int_eq, eq_intCast]
    exact ⟨intCast_mem z.A m, val_int_cast z m⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨add_mem hp.1 hq.1, by rw [has_value_at_add z hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact ⟨mul_mem hp.1 (hw i), by rw [residue_congr_mul z hp.1 (hw i), hp.2]⟩

private lemma det_mem_and_map_1 (z : FieldValuedPoint K F) {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K)
    (hM : ∀ i j, M i j ∈ z.A) : M.det ∈ z.A ∧ z.val M.det = (M.map z.val).det := by
  let N : Matrix n n z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hd : M.det = (N.det : K) := by
    rw [← z.A.subtype_apply, RingHom.map_det]
    rfl
  refine ⟨hd ▸ N.det.2, ?_⟩
  rw [hd, val_eq_hom_of_mem z N.det.2, RingHom.map_det]
  congr 1
  ext i j
  simp [N, val_eq_hom_of_mem z (hM i j)]

end Point

private theorem one_add_log_abs_discriminant_pos (F : Type) [Field F] [NumberField F] :
    0 < 1 + Real.log |(discr F : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  have := Real.log_nonneg h1
  linarith

private theorem ht_nonneg_of_number_field {F : Type} [Field F] [NumberField F] (a : F) : 0 ≤ ht a :=
  div_nonneg (zero_le_logHeight₁ a) (Nat.cast_nonneg _)

section Tangent
variable {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]

private theorem tangent_map {K L : Type} [Field K] [Field L] (f : K →+* L)
    {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → K} {v : σ → σ ⊕ ν → K} (h : Tangent_1 ρ x v) :
    Tangent_1 ρ (f ∘ x) fun s l => f (v s l) := by
  obtain ⟨h0, dif_105, h_loc_16134, hsum⟩ := h
  refine ⟨fun i => by rw [← map_aeval_int, h0, map_zero], ?_, fun s t => ?_, fun s i => ?_⟩
  · rw [det_eval_jacobian, ← map_aeval_int, ← det_eval_jacobian]
    exact (map_ne_zero f).2 dif_105
  · beta_reduce
    rw [h_loc_16134]
    split_ifs <;> simp
  · simp_rw [← map_aeval_int, ← map_mul, ← map_sum, hsum, map_zero]

variable {K F : Type} [Field K] [Field F]

private theorem tangent_specialization (z : FieldValuedPoint K F) {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x' : σ ⊕ ν → K}
    {v' : σ → σ ⊕ ν → K} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} (hx : ∀ l, x' l ∈ z.A)
    (wed_100 : ∀ s l, v' s l ∈ z.A) (hxv : ∀ l, z.val (x' l) = x l) (ht' : Tangent_1 ρ x' v')
    (ht : Tangent_1 ρ x v) :
    Tangent_1 ρ x fun s l => z.val (v' s l) := by
  have hx' : (fun l => z.val (x' l)) = x := funext hxv
  refine ⟨ht.1, ht.2.1, fun s t => ?_, fun s i => ?_⟩
  · beta_reduce
    rw [ht'.2.2.1]
    split_ifs
    exacts [val_100 z, place_val_zero z]
  · have hP : ∀ l, aeval x' (pderiv l (ρ i)) ∈ z.A ∧
        z.val (aeval x' (pderiv l (ρ i))) = aeval x (pderiv l (ρ i)) := fun l => by
      rw [← hx']
      exact place_aeval z x' hx _
    have hs := place_val_linear_combination z Finset.univ (fun l => v' s l * aeval x' (pderiv l (ρ i)))
      fun l => mul_mem (wed_100 s l) (hP l).1
    rw [ht'.2.2.2 s i, place_val_zero] at hs
    rw [hs.2]
    exact Finset.sum_congr rfl fun l _ => by rw [residue_congr_mul z (wed_100 s l) (hP l).1, (hP l).2]

private theorem tangent_lift_compatibility (z : FieldValuedPoint K F) {ι : Type} {x' : ι → K} {v' : σ → ι → K} {x : ι → F}
    {v : σ → ι → F} (hx : ∀ l, x' l ∈ z.A) (hinv : ∀ l, (x' l)⁻¹ ∈ z.A) (wed_100 : ∀ s l, v' s l ∈ z.A)
    (hxv : ∀ l, z.val (x' l) = x l) (h_loc_23247 : ∀ s l, z.val (v' s l) = v s l) (I : σ → ι) :
    z.val (coordinate_minor x' v' I) = coordinate_minor x v I := by
  have hM : ∀ s t, (Matrix.of fun s t => v' s (I t) / x' (I t)) s t ∈ z.A := fun s t => by
    simp only [Matrix.of_apply, div_eq_mul_inv]
    exact mul_mem (wed_100 _ _) (hinv _)
  rw [coordinate_minor, (det_mem_and_map_1 z _ hM).2, coordinate_minor]
  congr 1
  ext s t
  simp only [Matrix.map_apply, Matrix.of_apply, div_eq_mul_inv]
  rw [residue_congr_mul z (wed_100 _ _) (hinv _), map_inv_of_mem z (hx _) (hinv _), hxv, h_loc_23247]

end Tangent

theorem intermediate_field_condition_of_lift_1 : coset_growth_of_vojta_and_lift := by
  intro basis G G' hL exists_bihomogeneous_coordinates quot fib point small g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v
    c wed_100 hat h_arg_10105 hdisc hc
  classical
  have hG := hL.1
  obtain ⟨alg_size_arithmetic, exists_bounded_rational_representation, dependent, -, -, -, -, -, norm, -⟩ := exists_bihomogeneous_coordinates
  obtain ⟨X, c', x', T, hT, log_height_le_of_size_bound, hspec, house_zero_2⟩ := fib g σ ν F ρ S x v c hcard hρ hS wed_100 hat
  let E : FinitelyIndexedField := { K := X.K, τ := S.U ⊕ S.T, y := S.exists_embedding_transcendental_image c' (x' ∘ .inl), indep := log_height_le_of_size_bound.indep }
  have hσ : card σ ≤ g := by
    have := Fintype.card_sum (α := σ) (β := ν)
    omega
  have h_loc_640 : ∀ l, Alg_102 (G g) E.y (x' l) := log_height_le_of_size_bound.size.2.1
  have h_loc_11165 := log_height_le_of_size_bound.card_le
  have h_le_7478 : g ≤ G g := prime_power_window_bounds_1 hG g
  by_cases hind : AlgebraicIndependent ℚ (x' ∘ .inl)
  swap
  · left
    obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_9833⟩ :=
      dependent E (G g) σ (x' ∘ .inl) ⟨by simp only [E]; omega, by omega, fun s => h_loc_640 _⟩ hind
    exact ⟨H, h_ne_zero_173, effective_form_bound_mono (iterate_le_lift_1 hL (k := 2) (by norm_num) g) h_loc_24104,
      specialises_comp hspec (Sum.inr ∘ Sum.inl) H h_loc_9833⟩
  let K₀ := gen x'
  let x'' : σ ⊕ ν → K₀ := fun l => ⟨x' l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  let ι : K₀ →+* X.K := algebraMap K₀ X.K
  have htop : gen x'' = ⊤ := K₀.lift_injective (by
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl)
  have hsx : Specialises_1 x' x := specialises_comp hspec Sum.inr
  have h_loc_19154 : (Matrix.of fun i j => aeval x'' (pderiv (.inr j) (ρ i))).det ≠ 0 := by
    intro h0
    apply wed_100.2.1
    rw [det_eval_jacobian] at h0 ⊢
    refine hsx _ ?_
    have := congrArg ι h0
    rwa [map_aeval_int, map_zero] at this
  obtain ⟨aev_100, htan⟩ := basis σ ν K₀ ρ x'' htop
    (fun i => ι.injective (by rw [map_aeval_int, map_zero]; exact house_zero_2 i)) h_loc_19154
    (AlgebraicIndependent.of_comp K₀.val hind)
  have h_loc_4304 : ι ∘ x'' = x' := funext fun l => rfl
  let v' : σ → σ ⊕ ν → X.K := fun s l => ι (aev_100 s (x'' l))
  have h_loc_21899 : Tangent_1 ρ x' v' := h_loc_4304 ▸ tangent_map ι htan
  obtain ⟨-, h_le_85, h_mem_1544⟩ := quot g σ ν X.K ρ x' v' hcard hρ h_loc_21899
  have h_loc_17236 : ∀ s l, Alg_102 (G (G g)) E.y (v' s l) :=
    fun s l => (exists_bounded_rational_representation E (G g) (σ ⊕ ν)).1 x' _ h_loc_640 (h_le_85 s l)
  have h_loc_1167 : ∀ I, Alg_102 (G (G g)) E.y (coordinate_minor x' v' I) :=
    fun I => (exists_bounded_rational_representation E (G g) (σ ⊕ ν)).1 x' _ h_loc_640 (h_mem_1544 I)
  have h_loc_17498 : ∀ l, Alg_102 (G (G g)) E.y (x' l)⁻¹ :=
    fun l => (alg_size_arithmetic E (G g) _ _ (h_loc_640 l) (h_loc_640 l)).2.2.2.1
  let B := {I : σ → σ ⊕ ν // coordinate_minor x' v' I ≠ 0}
  let e := Fintype.equivFin σ
  let valuation_preserves_integrality_and_smallness := aev_100.reindex e
  let u : B → Fin (card σ) → K₀ := fun β i => x'' (β.1 (e.symm i))
  have h_loc_2086 : ∀ β : B, ι (der_108 valuation_preserves_integrality_and_smallness (u β)) = coordinate_minor x' v' β.1 := by
    intro β
    rw [der_108, coordinate_minor, RingHom.map_det, ← Matrix.det_submatrix_equiv_self e.symm]
    congr 1
    ext a i
    simp [valuation_preserves_integrality_and_smallness, u, v', x'', ι, Basis.reindex_apply, map_div₀]
  have hB : card σ + card B ≤ G (G g) := by
    have h1 : card B ≤ card (σ ⊕ ν) ^ card σ :=
      (Fintype.card_subtype_le _).trans Fintype.card_fun.le
    have h2 := add_pow_le_window hG hσ hcard
    have h3 := prime_power_window_bounds_1 hG (G g)
    omega
  have hFG : (⊤ : IntermediateField ℚ K₀).FG := by
    rw [← htop]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range _)
  obtain ⟨𝒢, h𝒢, h_loc_18716⟩ := small (G (G g)) X (S.U ⊕ S.T) S.γ (σ ⊕ ν) E.y c' x'
    (sized_mono (prime_power_window_bounds_1 hG _) log_height_le_of_size_bound) K₀ hFG ι (card σ) valuation_preserves_integrality_and_smallness (fun i => x'' (.inl (T i)))
    (funext hT) B u hB
    (fun a i => alg_111 (prime_power_window_bounds_1 hG _) (h_loc_640 _))
    fun a => ⟨fun h0 => a.2 (by rw [← h_loc_2086, h0, map_zero]), by rw [h_loc_2086]; exact h_loc_1167 _⟩
  let 𝒢' : Finset X.K := 𝒢 ∪ Finset.univ.image (fun p : σ × (σ ⊕ ν) => v' p.1 p.2) ∪
    Finset.univ.image fun l => (x' l)⁻¹
  have h1 : G g ≤ G (G g) := prime_power_window_bounds_1 hG _
  have h2 : G (G g) ≤ G (G (G g)) := prime_power_window_bounds_1 hG _
  have h3 : G (G (G g)) ≤ G (G (G (G g))) := prime_power_window_bounds_1 hG _
  have h_loc_20058 : subgroup_growth_condition (G (G (G (G g)))) E.y 𝒢' := by
    refine ⟨?_, fun f hf => ?_⟩
    · have shifted_commutator_sandwich_eq_zero := Finset.card_union_le (𝒢 ∪ Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2)
        (Finset.univ.image fun l => (x' l)⁻¹)
      have mul_106 := Finset.card_union_le 𝒢 (Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2)
      have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := Finset.card_image_le (s := (Finset.univ : Finset (σ × (σ ⊕ ν))))
        (f := fun p => v' p.1 p.2)
      have scaled_product_le_scaled_sq := Finset.card_image_le (s := (Finset.univ : Finset (σ ⊕ ν))) (f := fun l => (x' l)⁻¹)
      simp only [Finset.card_univ, Fintype.card_prod] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq
      have connected_invariant_open_comparison := Nat.mul_le_mul hσ hcard
      have card_orthogonal_set_le := sq_add_le_window hG g
      have differential_generating_system_seven : 𝒢'.card ≤ G (G (G g)) + G (G (G g)) := by linarith [h𝒢.1]
      exact differential_generating_system_seven.trans (add_le_prime_window hG le_rfl le_rfl)
    · simp only [𝒢', Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
      rcases hf with (hf | ⟨p, rfl⟩) | ⟨l, rfl⟩
      · exact alg_111 h3 (h𝒢.2 f hf)
      · exact alg_111 (h2.trans h3) (h_loc_17236 _ _)
      · exact alg_111 (h2.trans h3) (h_loc_17498 _)
  have extended_function_family : E.Inv_100 (G (G (G (G g)))) (Sum.elim c' x') := by
    refine ⟨by simp only [E]; omega, by simp only [Fintype.card_sum] at h_loc_11165 ⊢; omega, ?_⟩
    rintro (j | l)
    · exact alg_111 (h1.trans (h2.trans h3)) (log_height_le_of_size_bound.size.1 j)
    · exact alg_111 (h1.trans (h2.trans h3)) (h_loc_640 l)
  obtain ⟨h, h_loc_13043, log_height_linear_family, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := point E _ (S.γ ⊕ (σ ⊕ ν)) (Sum.elim c' x') 𝒢' extended_function_family log_height_le_of_size_bound.top h_loc_20058
  by_cases hh : aeval (Sum.elim c x) h = 0
  ·
    right; left
    let IsTerm : S.U ⊕ S.T → S.γ ⊕ (σ ⊕ ν) := Sum.elim (fun j => .inl j.1) fun i => .inr (.inl i.1)
    have hTm : Sum.elim c' x' ∘ IsTerm = E.y := by
      funext j
      rcases j with j | j <;> rfl
    have hw : ∀ l, Alg_102 (G (G (G (G (G g))))) E.y (Sum.elim c' x' l) := by
      have h4 := prime_power_window_bounds_1 hG (G (G (G (G g))))
      rintro (j | l)
      · exact alg_111 (h1.trans (h2.trans (h3.trans h4))) (log_height_le_of_size_bound.size.1 j)
      · exact alg_111 (h1.trans (h2.trans (h3.trans h4))) (h_loc_640 l)
    obtain ⟨H, h_ne_zero_173, h_loc_24104, hH⟩ := norm E _ _ (Sum.elim c' x') IsTerm h hTm hw h_loc_13043 log_height_linear_family
    refine ⟨H, h_ne_zero_173, effective_form_bound_mono (iterate_le_lift_1 hL (k := 6) (by norm_num) g) h_loc_24104, ?_⟩
    have hme_109 : Sum.elim c x ∘ IsTerm = S.exists_embedding_transcendental_image c (x ∘ .inl) := by
      funext j
      rcases j with j | j <;> rfl
    rw [← hme_109]
    exact hH F (Sum.elim c x) hspec hh
  obtain ⟨z, h_loc_22566, hzw⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings F (Sum.elim c x) hspec hh
  have hxA : ∀ l, x' l ∈ z.A := fun l => (hzw (.inr l)).1
  have hxv : ∀ l, z.val (x' l) = x l := fun l => (hzw (.inr l)).2
  have h_le_1258 : ∀ j, z.val (c' j) = c j := fun j => (hzw (.inl j)).2
  have h_lt_65 : ∀ s l, v' s l ∈ z.A := fun s l => h_loc_22566 _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (s, l)))))
  have h_loc_24839 : ∀ l, (x' l)⁻¹ ∈ z.A :=
    fun l => h_loc_22566 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
  have h_loc_23247 : ∀ s l, z.val (v' s l) = v s l := fun s l => congrFun (congrFun
    ((quot g σ ν F ρ x v hcard hρ wed_100).1 _ (tangent_specialization z hxA h_lt_65 hxv h_loc_21899 wed_100)) s) l
  have h_ne_41 : ∀ I, z.val (coordinate_minor x' v' I) = coordinate_minor x v I :=
    tangent_lift_compatibility z hxA h_loc_24839 h_lt_65 hxv h_loc_23247
  obtain ⟨a, b, ha, hb, hlt⟩ := h_arg_10105
  have h_loc_15134 : ∀ I, coordinate_minor x v I ≠ 0 → coordinate_minor x' v' I ≠ 0 :=
    fun I hI h0 => hI (by rw [← h_ne_41, h0, place_val_zero])
  let a' : InfinitePlace F → B := fun w => ⟨a w, h_loc_15134 _ (ha w)⟩
  let b' : FinitePlace F → B := fun w => ⟨b w, h_loc_15134 _ (hb w)⟩
  have hframe :
      adelic_height (fun β => z.val (ι (der_108 valuation_preserves_integrality_and_smallness (u β)))) (fun β i => z.val (ι (u β i))) a' b' =
      adelic_height (coordinate_minor x v) (fun I s => x (I s)) a b := by
    have shifted_commutator_sandwich_eq_zero : ∀ β : B, z.val (ι (der_108 valuation_preserves_integrality_and_smallness (u β))) = coordinate_minor x v β.1 :=
      fun β => by rw [h_loc_2086, h_ne_41]
    have mul_106 : ∀ (β : B) (w : FinitePlace F),
        (∃ i, w (z.val (ι (u β i))) ≠ 1) ↔ ∃ s, w (x (β.1 s)) ≠ 1 := fun β w => by
      change (∃ i, w (z.val (x' (β.1 (e.symm i)))) ≠ 1) ↔ _
      simp only [hxv]
      exact ⟨fun ⟨i, hi⟩ => ⟨_, hi⟩, fun ⟨s, hs⟩ => ⟨e s, by simpa using hs⟩⟩
    simp only [adelic_height, shifted_commutator_sandwich_eq_zero, a', b']
    refine congrArg (fun t => _ + t) (finsum_congr fun w => ?_)
    by_cases hw : ∃ s, w (x (b w s)) ≠ 1
    · rw [ite_eq_left ((mul_106 (b' w) w).2 hw), ite_eq_left hw]
    · rw [ite_eq_right (mt (mul_106 (b' w) w).1 hw), ite_eq_right hw]
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have h_loc_5449 : (finrank ℚ F : ℝ) * ∑ l, ht (x l) = ∑ l, logHeight₁ (x l) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [ht]; field_simp
  have hxJ : ∀ l, ht (x l) ≤ ∑ l, ht (x l) :=
    fun l => Finset.single_le_sum (fun l _ => ht_nonneg_of_number_field (x l)) (Finset.mem_univ l)
  generalize ∑ l, ht (x l) = J at hdisc hc h_loc_5449 hxJ ⊢
  have hfr : (finrank ℚ F : ℝ) * J ≤ ((G (G g) : ℕ) + 1 : ℝ) *
      adelic_height (fun β => z.val (ι (der_108 valuation_preserves_integrality_and_smallness (u β)))) (fun β i => z.val (ι (u β i))) a' b' := by
    rw [hframe, h_loc_5449]
    have shifted_commutator_sandwich_eq_zero : (0 : ℝ) ≤ ∑ l, logHeight₁ (x l) := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _
    have mul_106 : (g : ℝ) + 1 ≤ (G (G g) : ℕ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (h_le_7478.trans h1) 1
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∑ l, logHeight₁ (x l) <
        ((g : ℝ) + 1) * adelic_height (coordinate_minor x v) (fun I s => x (I s)) a b := by
      rw [one_div, inv_mul_lt_iff₀ (by positivity)] at hlt
      exact hlt
    have scaled_product_le_scaled_sq : 0 ≤ adelic_height (coordinate_minor x v) (fun I s => x (I s)) a b := by
      by_contra hneg
      push Not at hneg
      nlinarith
    nlinarith
  have hr0 : 0 < r := by
    by_contra hneg
    push Not at hneg
    nlinarith [(Nat.cast_nonneg g' : (0 : ℝ) ≤ g')]
  have h_le_422 : G (G (G g) + g') ≤ G' g' := by
    have shifted_commutator_sandwich_eq_zero : G (G g) ≤ G (G g') := maj_100 hG (i := 2) le_rfl (by omega)
    have mul_106 : g' ≤ G (G g') := maj_100 hG (i := 0) (j := 2) (by norm_num) le_rfl
    exact (hG.1 (add_le_prime_window hG shifted_commutator_sandwich_eq_zero mul_106)).trans (iterate_le_lift_1 hL (k := 4) (by norm_num) g')
  have h_le_413 : (G (G (G g) + g') : ℝ) ≤ G' g' := by exact_mod_cast h_le_422
  obtain ⟨H, h_ne_zero_173, h_loc_10253, h_loc_1738, h_loc_9833⟩ := h_loc_18716 F (G (G g) + g') r (by omega)
    (by push_cast; nlinarith [(Nat.cast_nonneg (G (G g)) : (0 : ℝ) ≤ _)]) z J
    (fun f hf => h_loc_22566 f (Finset.mem_union_left _ (Finset.mem_union_left _ hf)))
    ((mul_le_mul_of_nonneg_right h_le_413 (one_add_log_abs_discriminant_pos F).le).trans hdisc)
    (fun j => by rw [h_le_1258]; exact (mul_le_mul_of_nonneg_right h_le_413 (ht_nonneg_of_number_field _)).trans (hc j))
    (fun l => by rw [hxv]; exact hxJ l)
    a' b' hfr
  right; right
  refine ⟨rename T H, fun h0 => h_ne_zero_173 (rename_injective _ T.injective (by rw [h0, map_zero])),
    (totalDegree_rename_le T H).trans
      (h_loc_10253.trans (iterate_le_lift_1 hL (k := 3) (by norm_num) g)),
    fun α => ?_, ?_⟩
  · obtain ⟨β, rfl⟩ : ∃ β, Finsupp.mapDomain T β = α := ⟨Finsupp.mapDomain T.symm α, by
      rw [← Finsupp.mapDomain_comp, T.self_comp_symm, Finsupp.mapDomain_id]⟩
    rw [coeff_rename_mapDomain T T.injective]
    exact h_loc_1738 β
  · rw [eval_rename]
    convert h_loc_9833 using 3
    funext i
    simp [hT, hxv]

end w_arith.V.EffectiveForm_1.Field
