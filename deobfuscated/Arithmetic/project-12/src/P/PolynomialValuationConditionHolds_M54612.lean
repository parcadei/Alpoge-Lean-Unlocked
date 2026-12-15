import P.FieldValuedPoint_M60787

noncomputable section

namespace w_arith.ExtValProp

open Classical w_arith.PolyValuations w_arith.BaseValGeom IntermediateField


namespace polynomial_valuation_condition_holds_9

theorem valuation_group_ext {γ γ' : Γ} (h0 : γ ≠ 0) (h1 : γ' ≠ 0) (hl : eta_100 γ = eta_100 γ')
    (ho : sum_109 γ = sum_109 γ') : γ = γ' := by
  unfold eta_100 at hl
  unfold sum_109 at ho
  rw [dif_neg h0, dif_neg h1] at hl ho
  rw [← WithZero.coe_unzero h0, ← WithZero.coe_unzero h1]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by linarith)

theorem slope_nonneg_of_shift_le {A A' M len : ℝ} {o : ℤ} (hlen : 0 < len) (h1 : A' = A - len * o)
    (h2 : A' ≤ M) (h3 : A = M) : 0 ≤ o := by
  have h4 : (0 : ℝ) ≤ len * o := by linarith
  have h5 : (0 : ℝ) ≤ (o : ℝ) := by
    by_contra hneg
    push_neg at hneg
    nlinarith [mul_neg_of_pos_of_neg hlen hneg]
  exact_mod_cast h5

theorem complex_edge_induction {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) (P : C.V → Prop)
    (hP : ∀ x d x' d', C.Edge ⟨x, d⟩ ⟨x', d'⟩ → P x → P x') (x0 : C.V) (h0 : P x0) (x : C.V) :
    P x := by
  have back : ∀ z, Relation.ReflTransGen (fun y z => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) C.root z →
      P z → P C.root := by
    intro z h
    induction h with
    | refl => exact id
    | tail _ hbc ih =>
      intro hz
      obtain ⟨d, d', he⟩ := hbc
      exact ih (hP _ _ _ _ (C.symm _ _ he) hz)
  have key : ∀ y z, Relation.ReflTransGen (fun y z => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) y z →
      P y → P z := by
    intro y z h
    induction h with
    | refl => exact id
    | tail _ hbc ih =>
      intro hy
      obtain ⟨d, d', he⟩ := hbc
      exact hP _ _ _ _ he (ih hy)
  exact key _ _ (C.conn x) (back _ (C.conn x0) h0)

theorem sq_ne_zero_order_zero {X : Γ} (hX : X ≠ 0) (h_loc_23015 : sum_109 X = 0) :
    X ^ 2 ≠ 0 ∧ sum_109 (X ^ 2) = 0 := by
  refine ⟨pow_ne_zero 2 hX, ?_⟩
  have e : ∀ m : Multiplicative (ℝ ×ₗ ℤ),
      sum_109 (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by
    intro m
    unfold sum_109
    rw [dif_neg WithZero.coe_ne_zero]
    rfl
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp hX
  rw [← WithZero.coe_pow, e, toAdd_pow]
  rw [e] at h_loc_23015
  change -((2 • ofLex (Multiplicative.toAdd m)).2) = 0
  rw [Prod.smul_snd]
  have h2 : (ofLex (Multiplicative.toAdd m)).2 = 0 := by linarith
  rw [h2]
  simp

theorem complex_valuation_criterion (hT : pol_101) (hE : com_104) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => valuation_monomial_lt_comparison D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : Com_101 D a)
    (X : Γ) (hX : X ≠ 0) (h_loc_23015 : sum_109 X = 0) (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩)
    (h : valuation_parameter_1 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2) :
    valuation_parameter_1 D (C.S x').wei_121 (C.S x').δ0 a (algebraMap K F z) = X ^ 2 := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hsq := sq_ne_zero_order_zero hX h_loc_23015
  obtain ⟨hδ, len, -, hg⟩ := C.edge _ _ he
  obtain ⟨g, hgt, h1, h2⟩ := (hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a
    (algebraMap K F z) hz' ha (fun g hg' => (hg g hg').2.2)).1 _ (Set.mem_insert _ _)
  have h_loc_7995 : (C.S x).w d g = X ^ 2 := h1.symm.trans h
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h_loc_7995
    exact hsq.1 h_loc_7995.symm
  obtain ⟨ho, hl, -⟩ := hg g hgt
  have hd' : valuation_parameter_1 D ((C.S x').w d') ((C.S x').δ d') a (algebraMap K F z) = X ^ 2 := by
    have prime_measure_eq_3 : (C.S x).δ d = (C.S x').δ d' := hδ
    rw [← prime_measure_eq_3, h2]
    apply valuation_group_ext (((C.S x').w d').ne_zero_iff.mpr hg0) hsq.1
    · rw [hl, h_loc_7995, hsq.2]
      simp
    · rw [ho, h_loc_7995, hsq.2]
      simp
  obtain ⟨h_ne_zero_207, hdir⟩ := hT K F D (C.S x') a z X hz ha
  obtain ⟨-, hlg, -⟩ := hdir d'
  obtain ⟨symmetric_shear_conjugation, -, h3, -⟩ := (hE K F D (C.S x').wei_121 (C.S x').wei_121 (C.S x').δ0 a (algebraMap K F z)
    hz' ha (fun _ _ => Iff.rfl)).1 _ (Set.mem_insert _ _)
  apply valuation_group_ext h_ne_zero_207 hsq.1
  · rw [← hlg, hd']
  · rw [h3, (C.S x').sum_compl_eq_zero_1, hsq.2]

theorem exists_valuation_monomial_estimate (hE : com_104) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => valuation_monomial_lt_comparison D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : Com_101 D a)
    (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩) (q : Fin 3 × Bool) :
    measure_regular_on D ((C.S x).w d) ((C.S x).δ d) (exi_103 a (algebraMap K F z) q) ↔
      measure_regular_on D ((C.S x').w d') ((C.S x').δ d') (exi_103 a (algebraMap K F z) q) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hδ, len, -, hg⟩ := C.edge _ _ he
  have hmono := hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a (algebraMap K F z)
    (by rw [← map_pow, hz, map_neg, map_one]) ha (fun g hgt => (hg g hgt).2.2)
  have h := (hmono.2 q).1
  simp only at hδ
  rw [← hδ]
  exact h

theorem top_generic_tuple_estimate (hC : Choice) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : Com_101 D a)
    (htop : Top S a (algebraMap K F z) X) :
    LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X ∨ ∃ i, value_group_condition D S.wei_121 S.δ0 (pro_100 (algebraMap K F z) i a) X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  by_cases hr : ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q)
  · right
    obtain ⟨q, hq⟩ := hr
    obtain ⟨-, hc⟩ := hC K F D S.wei_121 S.δ0 a (algebraMap K F z) h2 S.mul_vec_projection hz' ha q
    obtain ⟨hx, hn, -⟩ := hc hq
    refine ⟨q.1, q.2, hq, ?_, ?_⟩
    · rw [← htop.2.1, hx]; rfl
    · have := htop.2.2.1
      rw [hn] at this
      exact this
  · left
    exact ⟨hr, htop.2.1, htop.2.2.1⟩

theorem directional_two_eq_base_1 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) : S.w d 2 = S.wei_121 2 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have eva_108 : (2 : F) ≠ 0 := by
    rw [h2]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  apply valuation_group_ext
  · exact (Valuation.ne_zero_iff _).mpr eva_108
  · exact (Valuation.ne_zero_iff _).mpr eva_108
  · exact S.size d 2
  · rw [S.sum_compl_eq_zero_1, h2, S.const d 2]

theorem eighth_root_tuple_bound (hC : Choice) (hT : pol_101) (hO : valuation_extension_condition_19) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : Com_101 D a)
    (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (s : Bool) (d : S.Dir)
    (hr : measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (i, s))) :
    value_group_condition D S.wei_121 S.δ0 (pro_100 (algebraMap K F z) i a) X := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  have h_loc_17252 : S.w d 2 < 1 := by rw [directional_two_eq_base_1 S d]; exact h2
  have hex : ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q) := by
    by_contra hno
    have hout : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X := ⟨hno, htop.2.1, htop.2.2.1⟩
    exact (hO K F D S a z X hz ha htop hout d).1 ⟨(i, s), hr⟩
  obtain ⟨⟨j, t⟩, hj⟩ := hex
  obtain ⟨s', hs'⟩ := ((hT K F D S a z X hz ha).2 d).2.2 j ⟨t, hj⟩
  have hij : i = j :=
    ((hC K F D (S.w d) (S.δ d) a _ h_loc_17252 (S.ap d) hζ ha (j, s')).2 hs').2.2 (i, s) hr
  subst hij
  obtain ⟨hx, hn, -⟩ := (hC K F D S.wei_121 S.δ0 a _ h2 S.mul_vec_projection hζ ha (i, t)).2 hj
  refine ⟨t, hj, ?_, ?_⟩
  · exact hx.symm.trans htop.2.1
  · exact hn ▸ htop.2.2.1

theorem twisted_directional_estimate (hC : Choice) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : Com_101 D a) (i : Fin 3) (d : S.Dir)
    (h : value_group_condition D (S.w d) (S.δ d) (pro_100 (algebraMap K F z) i a) X) :
    valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 := by
  obtain ⟨s, hr, hz2, -⟩ := h
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have h2 : algebraMap K F 2 ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero
    rwa [map_ofNat] at h2
  have exists_norm_reduction : S.w d 2 < 1 := by
    have e : S.w d 2 = S.wei_121 2 := by
      apply valuation_group_ext ((S.w d).ne_zero_iff.2 h_loc_7101) (S.wei_121.ne_zero_iff.2 h_loc_7101) (S.size d 2)
      rw [S.sum_compl_eq_zero_1]
      have hc := S.const d 2
      rwa [map_ofNat] at hc
    rw [e]
    have hs := S.small
    simpa using hs
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hx := ((hC K F D (S.w d) (S.δ d) a (algebraMap K F z) exists_norm_reduction (S.ap d) hζ ha (i, s)).2 hr).1
  rw [hx]
  exact hz2

theorem order_mul_eq_add {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) :
    eta_100 (γ * η) = eta_100 γ + eta_100 η ∧ sum_109 (γ * η) = sum_109 γ + sum_109 η := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hη
  rw [← WithZero.coe_mul]
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul,
    ofLex_add, Prod.fst_add, Prod.snd_add]
  exact ⟨trivial, by ring⟩

theorem power_coordinates {γ : Γ} (hγ : γ ≠ 0) (n : ℕ) :
    eta_100 (γ ^ n) = n * eta_100 γ ∧ sum_109 (γ ^ n) = n * sum_109 γ := by
  induction n with
  | zero =>
    have h1 : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    simp only [pow_zero, h1, eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
      toAdd_one, ofLex_zero, Prod.fst_zero, Prod.snd_zero, CharP.cast_eq_zero, zero_mul,
      neg_zero, and_self]
  | succ n ih =>
    rw [pow_succ, (order_mul_eq_add (pow_ne_zero n hγ) hγ).1,
      (order_mul_eq_add (pow_ne_zero n hγ) hγ).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem value_eq_of_zero_order {γ η : Γ} {len : ℝ} (h0 : γ = 0 ↔ η = 0) (ho : sum_109 η = -sum_109 γ)
    (hl : eta_100 η = eta_100 γ - len * sum_109 γ) (hγ : sum_109 γ = 0) : η = γ := by
  by_cases hz : γ = 0
  · rw [hz, ← h0.1 hz]
  · refine valuation_group_ext (fun h => hz (h0.2 h)) hz ?_ ?_
    · rw [hl, hγ]; simp
    · rw [ho, hγ]; simp

theorem edge_level_order_relation {h_mem_1711 h_loc_19751 h_le_2666 h_le_4011 : Γ} {len : ℝ} {n : ℕ} (hn : 0 < n)
    (h1 : h_mem_1711 = 0 ↔ h_le_2666 = 0) (h_le_1058 : sum_109 h_le_2666 = -sum_109 h_mem_1711) (level_ne_one : eta_100 h_le_2666 = eta_100 h_mem_1711 - len * sum_109 h_mem_1711)
    (h2 : h_loc_19751 = 0 ↔ h_le_4011 = 0) (h_loc_17390 : sum_109 h_le_4011 = -sum_109 h_loc_19751) (exc_100 : eta_100 h_le_4011 = eta_100 h_loc_19751 - len * sum_109 h_loc_19751)
    (h : h_mem_1711 = h_loc_19751 ^ n) : h_le_2666 = h_le_4011 ^ n := by
  by_cases hz : h_loc_19751 = 0
  · have e : h_mem_1711 = 0 := by rw [h, hz, zero_pow hn.ne']
    rw [h1.1 e, h2.1 hz, zero_pow hn.ne']
  · have h_loc_13417 : h_le_4011 ≠ 0 := fun e => hz (h2.2 e)
    have h_loc_14981 : h_mem_1711 ≠ 0 := by rw [h]; exact pow_ne_zero _ hz
    have h_le_3447 : h_le_2666 ≠ 0 := fun e => h_loc_14981 (h1.2 e)
    obtain ⟨a1, a2⟩ := power_coordinates hz n
    obtain ⟨evr_100, blm_100⟩ := power_coordinates h_loc_13417 n
    refine valuation_group_ext h_le_3447 (pow_ne_zero _ h_loc_13417) ?_ ?_
    · rw [level_ne_one, evr_100, exc_100, h, a1, a2]; push_cast; ring
    · rw [h_le_1058, blm_100, h_loc_17390, h, a2]; ring

theorem mem_bounded_products_of_mem {F : Type} [Field F] {L : List F} {g : F} {N : ℕ} (hN : 1 ≤ N)
    (hg : g ∈ L) : g ∈ bounded_multi_indices N L := by
  obtain ⟨n, rfl⟩ := List.get_of_mem hg
  refine ⟨fun j => if j = n then 1 else 0, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs
    · simp only [abs_one]; exact_mod_cast hN
    · simp
  · rw [Finset.prod_eq_single n]
    · simp
    · intro b _ hb; simp [hb]
    · simp

theorem bounded_indices_mono_1 {F : Type} [Field F] {L : List F} {g : F} (hg : g ∈ bounded_multi_indices 20 L) :
    g ∈ bounded_multi_indices 200 L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun j => (he j).trans (by norm_num), rfl⟩

theorem twisted_entry_mem_relations {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (i : Fin 3) :
    valuation_center_1 D δ (pro_100 ζ i a) ∈ exists_finite_bihomogeneous_relations D δ a ζ := by
  unfold exists_finite_bihomogeneous_relations
  refine List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩))
  refine List.mem_flatMap.2 ⟨0, List.mem_finRange 0, ?_⟩
  refine List.mem_append.2 (Or.inl ?_)
  simp [tra_100]

theorem directional_two_lt_one_3 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have eva_108 : (2 : F) ≠ 0 := two_ne_zero
  have e : S.w d 2 = S.wei_121 2 := by
    refine valuation_group_ext ((Valuation.ne_zero_iff _).2 eva_108) ((Valuation.ne_zero_iff _).2 eva_108)
      (S.size d 2) ?_
    rw [S.sum_compl_eq_zero_1 2, h2, S.const d 2]
  rw [e]
  simpa using S.small

theorem exists_valuation_monomial_complex (hC : Choice) (hE : com_104) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => valuation_monomial_lt_comparison D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : Com_101 D a)
    (X : Γ) (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩)
    (htop : Top (C.S x') a (algebraMap K F z) X) (i : Fin 3)
    (h : Full_1 D ((C.S x).w d) ((C.S x).δ d) (pro_100 (algebraMap K F z) i a) X) :
    Full_1 D ((C.S x').w d') ((C.S x').δ d') (pro_100 (algebraMap K F z) i a) X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hδ, len, -, homogeneous_component_mem_move⟩ := C.edge _ _ he
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have smo_100 := htop.2.2.2 d'
  have hX : X ≠ 0 := htop.1.1
  have h_loc_23015 : sum_109 X = 0 := htop.1.2.1
  have h_loc_2640 := (C.S x').ap d'
  change (C.S x).δ d = (C.S x').δ d' at hδ
  rw [← hδ] at smo_100 h_loc_2640 ⊢
  have hR : ∀ g ∈ valuation_monomial_lt_comparison D ((C.S x).δ d) a (algebraMap K F z),
      ((C.S x).w d g = 0 ↔ (C.S x').w d' g = 0) ∧ sum_109 ((C.S x').w d' g) = -sum_109 ((C.S x).w d g) ∧
        eta_100 ((C.S x').w d' g) = eta_100 ((C.S x).w d g) - len * sum_109 ((C.S x).w d g) := by
    intro g hg
    have hm := homogeneous_component_mem_move g hg
    exact ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], hm.1, hm.2.1⟩
  have h_le_7173 := hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a (algebraMap K F z) hz' ha
    (fun g hg => (homogeneous_component_mem_move g hg).2.2)
  have h_le_3895 := hC K F D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)
    (directional_two_lt_one_3 (C.S x) d) ((C.S x).ap d) hz' ha
  have h_loc_21797 := hC K F D ((C.S x').w d') ((C.S x).δ d) a (algebraMap K F z)
    (directional_two_lt_one_3 (C.S x') d') h_loc_2640 hz' ha
  obtain ⟨⟨s, hr, hz2, -⟩, hnb⟩ := h
  have hr' : measure_regular_on D ((C.S x').w d') ((C.S x).δ d) (exi_103 a (algebraMap K F z) (i, s)) :=
    ((h_le_7173.2 (i, s)).1).1 hr
  obtain ⟨hx1, -⟩ := (h_le_3895 (i, s)).2 hr
  obtain ⟨h_loc_3325, h_loc_6540, -⟩ := (h_loc_21797 (i, s)).2 hr'
  obtain ⟨g, hg, hxg, h_mem_579⟩ := h_le_7173.1 _ (Or.inl rfl)
  have hX2 : sum_109 (X ^ 2) = 0 := by rw [(power_coordinates hX 2).2, h_loc_23015]; simp
  have h_loc_7995 : (C.S x).w d g = X ^ 2 := by rw [← hxg, hx1]; exact hz2
  have h_loc_23046 : (C.S x').w d' g = (C.S x).w d g :=
    value_eq_of_zero_order (hR g hg).1 (hR g hg).2.1 (hR g hg).2.2 (by rw [h_loc_7995]; exact hX2)
  refine ⟨⟨s, hr', ?_, ?_⟩, ?_⟩
  · change distinguished_value_1 D _ _ (exi_103 a (algebraMap K F z) (i, s)) = X ^ 2
    rw [← h_loc_3325, h_mem_579, h_loc_23046, h_loc_7995]
  · change valuation_threshold D _ _ (exi_103 a (algebraMap K F z) (i, s)) ≤ _
    rw [← h_loc_6540]
    exact smo_100
  · rcases hnb with hnb | hnb
    · left
      have hq := (h_le_7173.2 (i, false)).2.2
      have hs : exi_103 a (algebraMap K F z) (i, false) = pro_100 (algebraMap K F z) i a := by
        simp [exi_103, max_101]
      rw [hs] at hq
      obtain ⟨g1, hg1, e1, h_loc_19995⟩ := hq _ (Or.inr (Or.inr (Or.inr rfl)))
      obtain ⟨g2, hg2, e2, h_loc_9570⟩ := hq _ (Or.inr (Or.inl rfl))
      have h1 := hR g1 (bounded_indices_mono_1 hg1)
      have h2 := hR g2 (bounded_indices_mono_1 hg2)
      rw [h_loc_19995, h_loc_9570]
      exact edge_level_order_relation (n := 8) (by norm_num) h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2
        (by rw [← e1, ← e2]; exact hnb)
    · right
      have hm : valuation_center_1 D ((C.S x).δ d) (pro_100 (algebraMap K F z) i a) ∈
          valuation_monomial_lt_comparison D ((C.S x).δ d) a (algebraMap K F z) :=
        mem_bounded_products_of_mem (by norm_num) (twisted_entry_mem_relations D _ a _ i)
      rw [value_eq_of_zero_order (hR _ hm).1 (hR _ hm).2.1 (hR _ hm).2.2 (by rw [hnb]; exact h_loc_23015)]
      exact hnb

theorem log_value_of_unit (u : Multiplicative (ℝ ×ₗ ℤ)) :
    eta_100 (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  unfold eta_100
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem order_eq_neg_second (u : Multiplicative (ℝ ×ₗ ℤ)) :
    sum_109 (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  unfold sum_109
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem value_coordinates_one : eta_100 (1 : Γ) = 0 ∧ sum_109 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, log_value_of_unit, order_eq_neg_second]
  exact ⟨rfl, neg_zero⟩

theorem lex_log_mul {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    eta_100 (x * y) = eta_100 x + eta_100 y ∧ sum_109 (x * y) = sum_109 x + sum_109 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, log_value_of_unit, log_value_of_unit, log_value_of_unit,
    order_eq_neg_second, order_eq_neg_second, order_eq_neg_second]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd u)).2 + (ofLex (Multiplicative.toAdd u')).2) = _
  ring

theorem div_coordinates_eq_sub {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    eta_100 (x / y) = eta_100 x - eta_100 y ∧ sum_109 (x / y) = sum_109 x - sum_109 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_div, log_value_of_unit, log_value_of_unit, log_value_of_unit,
    order_eq_neg_second, order_eq_neg_second, order_eq_neg_second]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd u)).2 - (ofLex (Multiplicative.toAdd u')).2) = _
  ring

theorem level_order_pow {x : Γ} (hx : x ≠ 0) (n : ℕ) :
    eta_100 (x ^ n) = n * eta_100 x ∧ sum_109 (x ^ n) = n * sum_109 x := by
  induction n with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; exact value_coordinates_one
  | succ n ih =>
    rw [pow_succ, (lex_log_mul (pow_ne_zero _ hx) hx).1,
      (lex_log_mul (pow_ne_zero _ hx) hx).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem primary_coordinate_mono {x y : Γ} (hx : x ≠ 0) (hxy : x ≤ y) : eta_100 x ≤ eta_100 y := by
  have hy : y ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr hx) hxy).ne'
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [log_value_of_unit, log_value_of_unit]
  exact Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr (WithZero.coe_le_coe.mp hxy))

theorem valuation_eighth_root_neg_one_7 {F : Type} [Field F] (v : Valuation F Γ) {ζ : F}
    (hz : ζ ^ 8 = -1) : v ζ = 1 := by
  have h_loc_9582 : v ζ ^ 8 = 1 := by rw [← v.map_pow, hz, v.map_neg, v.map_one]
  have h0 : v ζ ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num)] at h_loc_9582
    exact zero_ne_one h_loc_9582
  have hp := level_order_pow h0 8
  rw [h_loc_9582, value_coordinates_one.1, value_coordinates_one.2] at hp
  apply valuation_group_ext h0 one_ne_zero
  · rw [value_coordinates_one.1]
    have := hp.1
    push_cast at this
    linarith
  · rw [value_coordinates_one.2]
    have := hp.2
    push_cast at this
    omega

theorem max_preserves_weight_equivalence {x y x' y' : Γ} (hx : eta_100 x = eta_100 x' ∧ (x = 0 ↔ x' = 0))
    (hy : eta_100 y = eta_100 y' ∧ (y = 0 ↔ y' = 0)) :
    eta_100 (max x y) = eta_100 (max x' y') ∧ (max x y = 0 ↔ max x' y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, max_eq_right zero_le, max_eq_right zero_le]
    exact hy
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, max_eq_left zero_le, max_eq_left zero_le]
    exact hx
  have h_loc_23187 : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have h_loc_21736 : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  have hm : max x y ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr h0) (le_max_left x y)).ne'
  have hm' : max x' y' ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr h_loc_23187) (le_max_left x' y')).ne'
  refine ⟨?_, iff_of_false hm hm'⟩
  rcases le_total x y with h | h <;> rcases le_total x' y' with h' | h'
  · rw [max_eq_right h, max_eq_right h']
    exact hy.1
  · rw [max_eq_right h, max_eq_left h']
    have := primary_coordinate_mono h0 h
    have := primary_coordinate_mono h_loc_21736 h'
    linarith [hx.1, hy.1]
  · rw [max_eq_left h, max_eq_right h']
    have := primary_coordinate_mono h1 h
    have := primary_coordinate_mono h_loc_23187 h'
    linarith [hx.1, hy.1]
  · rw [max_eq_left h, max_eq_left h']
    exact hx.1

theorem level_zero_congr_min {x y x' y' : Γ} (hx : eta_100 x = eta_100 x' ∧ (x = 0 ↔ x' = 0))
    (hy : eta_100 y = eta_100 y' ∧ (y = 0 ↔ y' = 0)) :
    eta_100 (min x y) = eta_100 (min x' y') ∧ (min x y = 0 ↔ min x' y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, min_eq_left zero_le, min_eq_left zero_le]
    exact ⟨rfl, Iff.rfl⟩
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, min_eq_right zero_le, min_eq_right zero_le]
    exact ⟨rfl, Iff.rfl⟩
  have h_loc_23187 : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have h_loc_21736 : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  have hm : min x y ≠ 0 := by rcases min_choice x y with h | h <;> rw [h] <;> assumption
  have hm' : min x' y' ≠ 0 := by rcases min_choice x' y' with h | h <;> rw [h] <;> assumption
  refine ⟨?_, iff_of_false hm hm'⟩
  rcases le_total x y with h | h <;> rcases le_total x' y' with h' | h'
  · rw [min_eq_left h, min_eq_left h']
    exact hx.1
  · rw [min_eq_left h, min_eq_right h']
    have := primary_coordinate_mono h0 h
    have := primary_coordinate_mono h_loc_21736 h'
    linarith [hx.1, hy.1]
  · rw [min_eq_right h, min_eq_left h']
    have := primary_coordinate_mono h1 h
    have := primary_coordinate_mono h_loc_23187 h'
    linarith [hx.1, hy.1]
  · rw [min_eq_right h, min_eq_right h']
    exact hy.1

theorem level_zero_congr_mul {x y x' y' : Γ} (hx : eta_100 x = eta_100 x' ∧ (x = 0 ↔ x' = 0))
    (hy : eta_100 y = eta_100 y' ∧ (y = 0 ↔ y' = 0)) :
    eta_100 (x * y) = eta_100 (x' * y') ∧ (x * y = 0 ↔ x' * y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, zero_mul, zero_mul]
    exact ⟨rfl, Iff.rfl⟩
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, mul_zero, mul_zero]
    exact ⟨rfl, Iff.rfl⟩
  have h_loc_23187 : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have h_loc_21736 : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  refine ⟨?_, iff_of_false (mul_ne_zero h0 h1) (mul_ne_zero h_loc_23187 h_loc_21736)⟩
  rw [(lex_log_mul h0 h1).1, (lex_log_mul h_loc_23187 h_loc_21736).1, hx.1, hy.1]

theorem quotient_log_and_zero_congr {x y x' y' : Γ} (hx : eta_100 x = eta_100 x' ∧ (x = 0 ↔ x' = 0))
    (hy : eta_100 y = eta_100 y' ∧ (y = 0 ↔ y' = 0)) :
    eta_100 (x / y) = eta_100 (x' / y') ∧ (x / y = 0 ↔ x' / y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, zero_div, zero_div]
    exact ⟨rfl, Iff.rfl⟩
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, div_zero, div_zero]
    exact ⟨rfl, Iff.rfl⟩
  have h_loc_23187 : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have h_loc_21736 : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  refine ⟨?_, iff_of_false (div_ne_zero h0 h1) (div_ne_zero h_loc_23187 h_loc_21736)⟩
  rw [(div_coordinates_eq_sub h0 h1).1, (div_coordinates_eq_sub h_loc_23187 h_loc_21736).1, hx.1, hy.1]

theorem level_zero_congr_pow {x x' : Γ} (hx : eta_100 x = eta_100 x' ∧ (x = 0 ↔ x' = 0)) (n : ℕ) :
    eta_100 (x ^ n) = eta_100 (x' ^ n) ∧ (x ^ n = 0 ↔ x' ^ n = 0) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ⟨rfl, Iff.rfl⟩
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact level_zero_congr_mul ih hx

theorem sup_preserves_weight_equivalence {ι : Type} (s : Finset ι) (f f' : ι → Γ)
    (h : ∀ i, eta_100 (f i) = eta_100 (f' i) ∧ (f i = 0 ↔ f' i = 0)) :
    eta_100 (s.sup f) = eta_100 (s.sup f') ∧ (s.sup f = 0 ↔ s.sup f' = 0) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · exact ⟨rfl, Iff.rfl⟩
  · intro i s _ ih
    rw [Finset.sup_insert, Finset.sup_insert]
    exact max_preserves_weight_equivalence (h i) ih

theorem level_zero_congr_block_height {F : Type} [Field F] (v v' : Valuation F Γ)
    (wed_100 : ∀ g, eta_100 (v g) = eta_100 (v' g)) (b : Fin 4 → F) :
    eta_100 (scaled_from_cols_weight_le v b) = eta_100 (scaled_from_cols_weight_le v' b) ∧ (scaled_from_cols_weight_le v b = 0 ↔ scaled_from_cols_weight_le v' b = 0) := by
  have hg : ∀ g, eta_100 (v g) = eta_100 (v' g) ∧ (v g = 0 ↔ v' g = 0) :=
    fun g => ⟨wed_100 g, by rw [v.zero_iff, v'.zero_iff]⟩
  unfold scaled_from_cols_weight_le n746359
  exact quotient_log_and_zero_congr (level_zero_congr_min (max_preserves_weight_equivalence (hg _) (hg _))
    (max_preserves_weight_equivalence (hg _) (hg _))) (sup_preserves_weight_equivalence _ _ _ fun i => hg (b i))

theorem level_zero_congr_derivative_height {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v v' : Valuation F Γ) (wed_100 : ∀ g, eta_100 (v g) = eta_100 (v' g)) (b : Fin 4 → F) :
    eta_100 (f670928 D v b) = eta_100 (f670928 D v' b) ∧ (f670928 D v b = 0 ↔ f670928 D v' b = 0) := by
  have hg : ∀ g, eta_100 (v g) = eta_100 (v' g) ∧ (v g = 0 ↔ v' g = 0) :=
    fun g => ⟨wed_100 g, by rw [v.zero_iff, v'.zero_iff]⟩
  unfold f670928 n746359
  exact quotient_log_and_zero_congr (sup_preserves_weight_equivalence _ _ _ fun q => hg _)
    (level_zero_congr_pow (sup_preserves_weight_equivalence _ _ _ fun i => hg (b i)) 2)

theorem height_ne_zero_of_all_ne_zero {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) : n746359 v b ≠ 0 := by
  unfold n746359
  exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (hb 0)))
    (Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ 0))).ne'

theorem block_height_ne_zero {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) : scaled_from_cols_weight_le v b ≠ 0 := by
  unfold scaled_from_cols_weight_le
  refine div_ne_zero ?_ (height_ne_zero_of_all_ne_zero v b hb)
  rcases min_choice (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) with h | h <;> rw [h]
  · exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (hb 0))) (le_max_left _ _)).ne'
  · exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (hb 2))) (le_max_left _ _)).ne'

theorem generic_derivative_height_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (ha : w_arith.ExtValProp.Com_101 D a) : f670928 D v a ≠ 0 := by
  unfold f670928
  refine div_ne_zero ?_ (pow_ne_zero _ (height_ne_zero_of_all_ne_zero v a ha.ne))
  exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (ha.mat_109 0 1 (by decide))))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (exi_101 D a q.1 q.2))
      (Finset.mem_univ (0, 1)))).ne'

theorem block_height_unit_scaling {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a b : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (c : Fin 4 → K) (hc : ∀ i, v (algebraMap K F (c i)) = 1)
    (hb : ∀ i, b i = algebraMap K F (c i) * a (σ i)) : f670928 D v b = f670928 D v a := by
  have mat_106 : ∀ i j, v (exi_101 D b i j) = v (exi_101 D a (σ i) (σ j)) := by
    intro i j
    have h : exi_101 D b i j = algebraMap K F (c i) * algebraMap K F (c j) * exi_101 D a (σ i) (σ j) := by
      unfold exi_101
      rw [hb i, hb j, Derivation.leibniz, Derivation.leibniz, D.map_algebraMap, D.map_algebraMap]
      simp only [smul_eq_mul, mul_zero, add_zero]
      ring
    rw [h, map_mul, map_mul, hc, hc, one_mul, one_mul]
  have hn : n746359 v b = n746359 v a := by
    unfold n746359
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      show v (b i) ≤ _
      rw [hb i, map_mul, hc, one_mul]
      exact Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ _)
    · apply Finset.sup_le
      intro i _
      show v (a i) ≤ _
      have h1 : v (a i) = v (b (σ.symm i)) := by
        rw [hb, map_mul, hc, one_mul, Equiv.apply_symm_apply]
      rw [h1]
      exact Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ _)
  unfold f670928
  rw [hn]
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro q _
    show v (exi_101 D b q.1 q.2) ≤ _
    rw [mat_106]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (exi_101 D a q.1 q.2))
      (Finset.mem_univ (σ q.1, σ q.2))
  · apply Finset.sup_le
    intro q _
    show v (exi_101 D a q.1 q.2) ≤ _
    have h1 : v (exi_101 D a q.1 q.2) = v (exi_101 D b (σ.symm q.1) (σ.symm q.2)) := by
      rw [mat_106, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [h1]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (exi_101 D b q.1 q.2))
      (Finset.mem_univ (σ.symm q.1, σ.symm q.2))

theorem transformed_entry_eq_scalar_mul {K F : Type} [Field K] [Field F] [Algebra K F]
    (a : Fin 4 → F) (z : K) (i : Fin 3) : ∃ (σ : Equiv.Perm (Fin 4)) (c : Fin 4 → K),
      (∀ j, c j = 1 ∨ c j = z) ∧
        ∀ j, pro_100 (algebraMap K F z) i a j = algebraMap K F (c j) * a (σ j) := by
  fin_cases i
  · refine ⟨Equiv.refl _, fun _ => 1, fun _ => Or.inl rfl, fun j => ?_⟩
    simp [pro_100]
  · refine ⟨Equiv.swap 1 2, fun _ => 1, fun _ => Or.inl rfl, fun j => ?_⟩
    fin_cases j <;> simp [pro_100, Equiv.swap_apply_of_ne_of_ne]
  · refine ⟨Equiv.swap 1 3, ![1, z, 1, z], fun j => ?_, fun j => ?_⟩
    · fin_cases j <;> simp
    · fin_cases j <;> simp [pro_100, Equiv.swap_apply_of_ne_of_ne]

theorem root_transform_preserves_derivative_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (i : Fin 3) : f670928 D v (pro_100 (algebraMap K F z) i a) = f670928 D v a := by
  have wed_100 : v (algebraMap K F z) = 1 :=
    valuation_eighth_root_neg_one_7 v (by rw [← map_pow, hz, map_neg, map_one])
  obtain ⟨σ, c, hc, hb⟩ := transformed_entry_eq_scalar_mul a z i
  refine block_height_unit_scaling D v a _ σ c (fun j => ?_) hb
  rcases hc j with h | h <;> rw [h]
  · rw [map_one, map_one]
  · exact wed_100

theorem twisted_entries_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : ∀ j, a j ≠ 0) (i : Fin 3) :
    ∀ j, pro_100 (algebraMap K F z) i a j ≠ 0 := by
  have h_loc_8439 : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  obtain ⟨σ, c, hc, hb⟩ := transformed_entry_eq_scalar_mul a z i
  intro j
  rw [hb j]
  refine mul_ne_zero ?_ (ha _)
  rcases hc j with h | h <;> rw [h]
  · rw [map_one]
    exact one_ne_zero
  · exact (map_ne_zero (algebraMap K F)).mpr h_loc_8439

theorem mem_larger_bounded_products {F : Type} [Field F] (L : List F) {g : F} (h : g ∈ bounded_multi_indices 20 L) :
    g ∈ bounded_multi_indices 200 L := by
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e, fun i => (he i).trans (by norm_num), rfl⟩

theorem log_value_transport {F : Type} [Field F] (v v' : Valuation F Γ) (T : Set F) (len : ℝ)
    (hT : ∀ g ∈ T, eta_100 (v' g) = eta_100 (v g) - len * sum_109 (v g))
    (f : Valuation F Γ → Γ) (hf : ∃ g ∈ T, f v = v g ∧ f v' = v' g) :
    eta_100 (f v') = eta_100 (f v) - len * sum_109 (f v) := by
  obtain ⟨g, hg, h1, h2⟩ := hf
  rw [h1, h2]
  exact hT g hg

theorem complex_eighth_root_condition (hE : com_104) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => valuation_monomial_lt_comparison D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : Com_101 D a)
    (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩) :
    ∃ len : ℝ, 0 < len ∧ ∀ i : Fin 3,
      eta_100 (scaled_from_cols_weight_le (C.S x').wei_121 (pro_100 (algebraMap K F z) i a) * f670928 D (C.S x').wei_121 a) =
        eta_100 (scaled_from_cols_weight_le (C.S x).wei_121 (pro_100 (algebraMap K F z) i a) * f670928 D (C.S x).wei_121 a) -
          len * sum_109 (scaled_from_cols_weight_le ((C.S x).w d) (pro_100 (algebraMap K F z) i a) * f670928 D ((C.S x).w d) a) ∧
      eta_100 (derivation_embedding_entry D (C.S x').wei_121 (pro_100 (algebraMap K F z) i a)) =
        eta_100 (derivation_embedding_entry D (C.S x).wei_121 (pro_100 (algebraMap K F z) i a)) -
          len * sum_109 (derivation_embedding_entry D ((C.S x).w d) (pro_100 (algebraMap K F z) i a)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨-, len, hlen, h_le_937⟩ := C.edge _ _ he
  have hT : ∀ g ∈ w_arith.ExtValProp.valuation_monomial_lt_comparison D ((C.S x).δ d) a (algebraMap K F z),
      sum_109 ((C.S x').w d' g) = -sum_109 ((C.S x).w d g) ∧
        eta_100 ((C.S x').w d' g) = eta_100 ((C.S x).w d g) - len * sum_109 ((C.S x).w d g) ∧
        ((C.S x).w d g ≤ 1 ↔ (C.S x').w d' g ≤ 1) := h_le_937
  obtain ⟨number_field_polynomial_4, double_block_equiv_1⟩ := hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a
    (algebraMap K F z) hz' ha (fun g hg => (hT g hg).2.2)
  have hT' : ∀ g ∈ w_arith.ExtValProp.valuation_monomial_lt_comparison D ((C.S x).δ d) a (algebraMap K F z),
      eta_100 ((C.S x').w d' g) = eta_100 ((C.S x).w d g) - len * sum_109 ((C.S x).w d g) :=
    fun g hg => (hT g hg).2.1
  have hep := log_value_transport _ _ _ len hT' (fun v => f670928 D v a)
    (number_field_polynomial_4 _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  refine ⟨len, hlen, fun i => ?_⟩
  obtain ⟨-, -, hq⟩ := double_block_equiv_1 (i, false)
  obtain ⟨g, hg, h1, h2⟩ := hq _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have aev_102 := log_value_transport _ _ _ len hT' (fun v => scaled_from_cols_weight_le v (pro_100 (algebraMap K F z) i a))
    ⟨g, mem_larger_bounded_products _ hg, h1, h2⟩
  have hb := twisted_entries_ne_zero a z hz ha.ne i
  have hs0 : ∀ v : Valuation F Γ, scaled_from_cols_weight_le v (pro_100 (algebraMap K F z) i a) ≠ 0 :=
    fun v => block_height_ne_zero v _ hb
  have he0 : ∀ v : Valuation F Γ, f670928 D v a ≠ 0 := fun v => generic_derivative_height_ne_zero D v a ha
  have log_height_le_of_size_bound : ∀ (y : C.V) (e : (C.S y).Dir),
      eta_100 (scaled_from_cols_weight_le (C.S y).wei_121 (pro_100 (algebraMap K F z) i a)) =
               eta_100 (scaled_from_cols_weight_le ((C.S y).w e) (pro_100 (algebraMap K F z) i a)) ∧
        eta_100 (f670928 D (C.S y).wei_121 a) = eta_100 (f670928 D ((C.S y).w e) a) := fun y e =>
    ⟨(level_zero_congr_block_height _ _ (fun g => ((C.S y).size e g).symm) _).1,
      (level_zero_congr_derivative_height D _ _ (fun g => ((C.S y).size e g).symm) a).1⟩
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := log_height_le_of_size_bound x d
  obtain ⟨ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := log_height_le_of_size_bound x' d'
  unfold derivation_embedding_entry
  rw [root_transform_preserves_derivative_bound D _ a z hz i, root_transform_preserves_derivative_bound D _ a z hz i,
    root_transform_preserves_derivative_bound D _ a z hz i]
  rw [(lex_log_mul (hs0 _) (he0 _)).1, (lex_log_mul (hs0 _) (he0 _)).1,
    (lex_log_mul (hs0 _) (he0 _)).2, (div_coordinates_eq_sub (he0 _) (hs0 _)).1,
    (div_coordinates_eq_sub (he0 _) (hs0 _)).1, (div_coordinates_eq_sub (he0 _) (hs0 _)).2]
  push_cast
  constructor
  · rw [mul_add]
    linarith
  · rw [mul_sub]
    linarith

theorem zero_order_eq_zero_1 : sum_109 (0 : Γ) = 0 := by
  unfold sum_109
  simp

theorem order_inv_10 (x : Γ) : sum_109 x⁻¹ = -sum_109 x := by
  by_cases hx : x = 0
  · subst hx
    simp [zero_order_eq_zero_1]
  · obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
    rw [← WithZero.coe_inv]
    unfold sum_109
    rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
    simp only [WithZero.unzero_coe, toAdd_inv]
    rfl

theorem order_mul_or_zero (x y : Γ) : sum_109 (x * y) = 0 ∨ sum_109 (x * y) = sum_109 x + sum_109 y := by
  by_cases hx : x = 0
  · left
    subst hx
    simp [zero_order_eq_zero_1]
  by_cases hy : y = 0
  · left
    subst hy
    simp [zero_order_eq_zero_1]
  right
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨h, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  unfold sum_109
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_mul]
  change -((ofLex (Multiplicative.toAdd g)).2 + (ofLex (Multiplicative.toAdd h)).2) = _
  ring

theorem order_div_or_zero (x y : Γ) : sum_109 (x / y) = 0 ∨ sum_109 (x / y) = sum_109 x - sum_109 y := by
  rw [div_eq_mul_inv]
  rcases order_mul_or_zero x y⁻¹ with h | h
  · exact Or.inl h
  · right
    rw [h, order_inv_10]
    ring

theorem order_max_cases (x y : Γ) : sum_109 (max x y) = sum_109 x ∨ sum_109 (max x y) = sum_109 y := by
  rcases max_choice x y with h | h <;> simp [h]

theorem order_min_cases (x y : Γ) : sum_109 (min x y) = sum_109 x ∨ sum_109 (min x y) = sum_109 y := by
  rcases min_choice x y with h | h <;> simp [h]

theorem order_univ_sup_zero {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → Γ)
    (h : ∀ i, sum_109 (f i) = 0) : sum_109 (Finset.univ.sup f) = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  rw [hi]
  exact h i

theorem valuation_of_eighth_power_neg_one {F : Type} [Field F] (w : Valuation F Γ) (ζ : F)
    (h : ζ ^ 8 = -1) : w ζ = 1 := by
  have h_loc_9582 : w ζ ^ 8 = 1 := by rw [← map_pow, h, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · have := pow_lt_one₀ (zero_le : (0 : Γ) ≤ w ζ) h1 (n := 8) (by norm_num)
    rw [h_loc_9582] at this
    exact absurd this (lt_irrefl 1)
  · exact h1
  · have := one_lt_pow₀ h1 (n := 8) (by norm_num)
    rw [h_loc_9582] at this
    exact absurd this (lt_irrefl 1)

theorem exists_twist_perm {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (i : Fin 3) :
    ∃ (σ : Fin 4 ≃ Fin 4) (c : Fin 4 → F), (∀ j, pro_100 ζ i a j = c j * a (σ j)) ∧
      ∀ j, c j = 1 ∨ c j = ζ := by
  fin_cases i
  · exact ⟨Equiv.refl _, fun _ => 1, fun j => by simp [pro_100], fun _ => Or.inl rfl⟩
  · refine ⟨Equiv.swap 1 2, fun _ => 1, fun j => ?_, fun _ => Or.inl rfl⟩
    fin_cases j <;> simp [pro_100, Equiv.swap_apply_of_ne_of_ne]
  · refine ⟨Equiv.swap 1 3, ![1, ζ, 1, ζ], fun j => ?_, fun j => ?_⟩
    · fin_cases j <;> simp [pro_100, Equiv.swap_apply_of_ne_of_ne]
    · fin_cases j <;> simp

theorem height_scaled_permutation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a b : Fin 4 → F) (σ : Fin 4 ≃ Fin 4) (c : Fin 4 → F)
    (hb : ∀ j, b j = c j * a (σ j)) (hc : ∀ j, w (c j) = 1 ∧ D (c j) = 0) :
    n746359 w b = n746359 w a ∧ f670928 D w b = f670928 D w a := by
  have hw : ∀ j, w (b j) = w (a (σ j)) := fun j => by rw [hb, map_mul, (hc j).1, one_mul]
  have mat_106 : ∀ p q, w (exi_101 D b p q) = w (exi_101 D a (σ p) (σ q)) := by
    intro p q
    have : exi_101 D b p q = c p * c q * exi_101 D a (σ p) (σ q) := by
      simp only [exi_101, hb, Derivation.leibniz, (hc p).2, (hc q).2, smul_eq_mul]
      ring
    rw [this, map_mul, map_mul, (hc p).1, (hc q).1, one_mul, one_mul]
  have hn : n746359 w b = n746359 w a := by
    unfold n746359
    apply le_antisymm
    · exact Finset.sup_le fun j _ => (hw j).symm ▸
        Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ j))
    · refine Finset.sup_le fun j _ => ?_
      have := Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ (σ.symm j))
      simpa [hw] using this
  refine ⟨hn, ?_⟩
  unfold f670928
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => (mat_106 q.1 q.2).symm ▸
      Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2))
  · refine Finset.sup_le fun q _ => ?_
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))
      (Finset.mem_univ (σ.symm q.1, σ.symm q.2))
    simpa [mat_106] using this

theorem block_height_eq_min_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) : scaled_from_cols_weight_le w b = min (e721402 w b) (e721402 w (exi_116 b)) := by
  have hn : n746359 w (exi_116 b) = n746359 w b :=
    (height_scaled_permutation D w b (exi_116 b) ((Equiv.swap 0 2).trans (Equiv.swap 1 3)) (fun _ => 1)
      (fun j => by fin_cases j <;> simp [exi_116, Equiv.swap_apply_of_ne_of_ne])
      (fun _ => ⟨map_one w, D.map_one_eq_zero⟩)).1
  have hmono : Monotone fun x : Γ => x / n746359 w b := fun x y hxy => by
    simp only [div_eq_mul_inv]
    rw [mul_comm x, mul_comm y]
    exact mul_le_mul_right hxy _
  unfold scaled_from_cols_weight_le e721402
  rw [hn]
  simpa [exi_116] using hmono.map_min

theorem directional_eighth_root_condition (hF : pol_109) (hN : pol_112) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (B : Set F) (hz : z ^ 8 = -1) (ha : Com_101 D a) (hm : quartic_coordinate_condition K a)
    (hb : exists_valuation_adapted_coordinates D a ⊆ B) (d : S.Dir)
    (hd : S.IndependentTriple B d ∨ ∃ n : ℤ, 0 ≤ n ∧ S.directional_order_condition (valuation_monomial_lt_comparison D (S.δ d) a (algebraMap K F z)) n d) (i : Fin 3) :
    0 ≤ sum_109 (scaled_from_cols_weight_le (S.w d) (pro_100 (algebraMap K F z) i a) * f670928 D (S.w d) a) ∧
      0 ≤ sum_109 (derivation_embedding_entry D (S.w d) (pro_100 (algebraMap K F z) i a)) := by
  have h_loc_8115 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ : S.w d (algebraMap K F z) = 1 := valuation_of_eighth_power_neg_one _ _ h_loc_8115
  have h_loc_8592 : D (algebraMap K F z) = 0 := D.map_algebraMap z
  obtain ⟨σ, c, extended_function_family, hc⟩ := exists_twist_perm (algebraMap K F z) a i
  have hc' : ∀ j, S.w d (c j) = 1 ∧ D (c j) = 0 := fun j => by
    rcases hc j with h | h <;> rw [h]
    · exact ⟨map_one _, D.map_one_eq_zero⟩
    · exact ⟨hζ, h_loc_8592⟩
  have h_le_562 := height_scaled_permutation D (S.w d) a _ σ c extended_function_family hc'
  have key : sum_109 (scaled_from_cols_weight_le (S.w d) (pro_100 (algebraMap K F z) i a)) = 0 ∧ 0 ≤ sum_109 (f670928 D (S.w d) a) := by
    rcases hd with hme_109 | ⟨n, hn, product_index_transfer⟩
    · have h := (hF K F D S a z 1 hz ha d B hb hme_109).2.2
      have haj : ∀ j, sum_109 (S.w d (a j)) = 0 := fun j => h _ ⟨j, j, Or.inl rfl⟩
      have h_loc_7991 : ∀ j, sum_109 (S.w d (pro_100 (algebraMap K F z) i a j)) = 0 := fun j => by
        rw [extended_function_family j, map_mul, (hc' j).1, one_mul]
        exact haj _
      have hnA : sum_109 (n746359 (S.w d) a) = 0 := order_univ_sup_zero _ haj
      have h_lt_995 : sum_109 (n746359 (S.w d) a ^ 2) = 0 := by
        rw [pow_two]
        rcases order_mul_or_zero (n746359 (S.w d) a) (n746359 (S.w d) a) with h1 | h1 <;> omega
      constructor
      · unfold scaled_from_cols_weight_le
        rw [h_le_562.1]
        have hm : sum_109 (min (max (S.w d (pro_100 (algebraMap K F z) i a 0))
            (S.w d (pro_100 (algebraMap K F z) i a 1))) (max (S.w d (pro_100 (algebraMap K F z) i a 2))
            (S.w d (pro_100 (algebraMap K F z) i a 3)))) = 0 := by
          rcases order_min_cases (max (S.w d (pro_100 (algebraMap K F z) i a 0))
            (S.w d (pro_100 (algebraMap K F z) i a 1))) (max (S.w d (pro_100 (algebraMap K F z) i a 2))
            (S.w d (pro_100 (algebraMap K F z) i a 3))) with h1 | h1 <;> rw [h1]
          · rcases order_max_cases (S.w d (pro_100 (algebraMap K F z) i a 0))
              (S.w d (pro_100 (algebraMap K F z) i a 1)) with h2 | h2 <;> rw [h2] <;> exact h_loc_7991 _
          · rcases order_max_cases (S.w d (pro_100 (algebraMap K F z) i a 2))
              (S.w d (pro_100 (algebraMap K F z) i a 3)) with h2 | h2 <;> rw [h2] <;> exact h_loc_7991 _
        rcases order_div_or_zero _ (n746359 (S.w d) a) with h1 | h1 <;> omega
      · unfold f670928
        have hs : sum_109 (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (exi_101 D a q.1 q.2)) = 0 :=
          order_univ_sup_zero _ fun q => h _ ⟨q.1, q.2, Or.inr (Or.inr (Or.inr rfl))⟩
        rcases order_div_or_zero
          (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (exi_101 D a q.1 q.2))
          (n746359 (S.w d) a ^ 2) with h1 | h1 <;> omega
    · have h := hN K F D S a z 1 hz ha hm d n hn product_index_transfer
      have h0 := (h.2.2.2 (i, false)).1
      have h1 := (h.2.2.2 (i, true)).1
      simp only [exi_103, max_101] at h0 h1
      refine ⟨?_, h.2.2.1⟩
      rw [block_height_eq_min_1 D]
      rcases order_min_cases (e721402 (S.w d) (pro_100 (algebraMap K F z) i a))
        (e721402 (S.w d) (exi_116 (pro_100 (algebraMap K F z) i a))) with h2 | h2 <;> rw [h2]
      · exact h0
      · exact h1
  obtain ⟨hs, he⟩ := key
  unfold derivation_embedding_entry
  rw [h_le_562.2]
  constructor
  · rcases order_mul_or_zero (scaled_from_cols_weight_le (S.w d) (pro_100 (algebraMap K F z) i a)) (f670928 D (S.w d) a)
      with h | h <;> omega
  · rcases order_div_or_zero (f670928 D (S.w d) a) (scaled_from_cols_weight_le (S.w d) (pro_100 (algebraMap K F z) i a))
      with h | h <;> omega

theorem sum_compl_coordinates_eq_neg_snd (m : Multiplicative (ℝ ×ₗ ℤ)) :
    eta_100 (m : Γ) = (ofLex (Multiplicative.toAdd m)).1 ∧
      sum_109 (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by
  unfold eta_100 sum_109
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp

theorem exists_coe_of_ne_zero {γ : Γ} (h : γ ≠ 0) :
    ∃ m : Multiplicative (ℝ ×ₗ ℤ), (m : Γ) = γ :=
  ⟨_, WithZero.coe_unzero h⟩

theorem ne_zero_of_ne_zero_of_le {γ γ' : Γ} (h : γ ≠ 0) (hle : γ ≤ γ') : γ' ≠ 0 := by
  rintro rfl
  exact h (le_antisymm hle zero_le)

theorem lex_value_le_iff {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ ≤ γ' ↔ eta_100 γ < eta_100 γ' ∨ eta_100 γ = eta_100 γ' ∧ sum_109 γ' ≤ sum_109 γ := by
  obtain ⟨m, rfl⟩ := exists_coe_of_ne_zero h
  obtain ⟨m', rfl⟩ := exists_coe_of_ne_zero h'
  rw [(sum_compl_coordinates_eq_neg_snd m).1, (sum_compl_coordinates_eq_neg_snd m').1, (sum_compl_coordinates_eq_neg_snd m).2,
    (sum_compl_coordinates_eq_neg_snd m').2, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩

theorem log_value_le_of_le_2 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hle : γ ≤ γ') :
    eta_100 γ ≤ eta_100 γ' := by
  rcases (lex_value_le_iff h h').1 hle with h1 | ⟨h1, -⟩
  · exact h1.le
  · exact h1.le

theorem multiplication_coordinate_formula {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    eta_100 (γ * γ') = eta_100 γ + eta_100 γ' ∧ sum_109 (γ * γ') = sum_109 γ + sum_109 γ' := by
  obtain ⟨m, rfl⟩ := exists_coe_of_ne_zero h
  obtain ⟨m', rfl⟩ := exists_coe_of_ne_zero h'
  rw [← WithZero.coe_mul, (sum_compl_coordinates_eq_neg_snd _).1, (sum_compl_coordinates_eq_neg_snd _).2,
    (sum_compl_coordinates_eq_neg_snd m).1, (sum_compl_coordinates_eq_neg_snd m).2, (sum_compl_coordinates_eq_neg_snd m').1,
    (sum_compl_coordinates_eq_neg_snd m').2]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd m)).2 + (ofLex (Multiplicative.toAdd m')).2) = _
  ring

theorem division_coordinate_formula {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    eta_100 (γ / γ') = eta_100 γ - eta_100 γ' ∧ sum_109 (γ / γ') = sum_109 γ - sum_109 γ' := by
  obtain ⟨m, rfl⟩ := exists_coe_of_ne_zero h
  obtain ⟨m', rfl⟩ := exists_coe_of_ne_zero h'
  rw [← WithZero.coe_div, (sum_compl_coordinates_eq_neg_snd _).1, (sum_compl_coordinates_eq_neg_snd _).2,
    (sum_compl_coordinates_eq_neg_snd m).1, (sum_compl_coordinates_eq_neg_snd m).2, (sum_compl_coordinates_eq_neg_snd m').1,
    (sum_compl_coordinates_eq_neg_snd m').2]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd m)).2 - (ofLex (Multiplicative.toAdd m')).2) = _
  ring

theorem log_value_max_1 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    eta_100 (max x y) = max (eta_100 x) (eta_100 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (log_value_le_of_le_2 hx hy h)]
  · rw [max_eq_left h, max_eq_left (log_value_le_of_le_2 hy hx h)]

theorem log_value_min_1 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    eta_100 (min x y) = min (eta_100 x) (eta_100 y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (log_value_le_of_le_2 hx hy h)]
  · rw [min_eq_right h, min_eq_right (log_value_le_of_le_2 hy hx h)]

theorem first_coord_max_congr_of_ne_zero {x x' y y' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ eta_100 x = eta_100 x')
    (hy : y ≠ 0 ∧ y' ≠ 0 ∧ eta_100 y = eta_100 y') :
    max x y ≠ 0 ∧ max x' y' ≠ 0 ∧ eta_100 (max x y) = eta_100 (max x' y') := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨h4, h5, abv_100⟩ := hy
  refine ⟨ne_zero_of_ne_zero_of_le h1 (le_max_left _ _), ne_zero_of_ne_zero_of_le h2 (le_max_left _ _), ?_⟩
  rw [log_value_max_1 h1 h4, log_value_max_1 h2 h5, h3, abv_100]

theorem log_min_congr {x x' y y' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ eta_100 x = eta_100 x')
    (hy : y ≠ 0 ∧ y' ≠ 0 ∧ eta_100 y = eta_100 y') :
    min x y ≠ 0 ∧ min x' y' ≠ 0 ∧ eta_100 (min x y) = eta_100 (min x' y') := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨h4, h5, abv_100⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · rcases min_choice x y with e | e <;> rw [e] <;> assumption
  · rcases min_choice x' y' with e | e <;> rw [e] <;> assumption
  · rw [log_value_min_1 h1 h4, log_value_min_1 h2 h5, h3, abv_100]

theorem quotient_weight_congruence {x x' y y' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ eta_100 x = eta_100 x')
    (hy : y ≠ 0 ∧ y' ≠ 0 ∧ eta_100 y = eta_100 y') :
    x / y ≠ 0 ∧ x' / y' ≠ 0 ∧ eta_100 (x / y) = eta_100 (x' / y') := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨h4, h5, abv_100⟩ := hy
  refine ⟨div_ne_zero h1 h4, div_ne_zero h2 h5, ?_⟩
  rw [(division_coordinate_formula h1 h4).1, (division_coordinate_formula h2 h5).1, h3, abv_100]

theorem level_sq_congr {x x' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ eta_100 x = eta_100 x') :
    x ^ 2 ≠ 0 ∧ x' ^ 2 ≠ 0 ∧ eta_100 (x ^ 2) = eta_100 (x' ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨pow_ne_zero _ h1, pow_ne_zero _ h2, ?_⟩
  rw [pow_two, pow_two, (multiplication_coordinate_formula h1 h1).1, (multiplication_coordinate_formula h2 h2).1, h3]

theorem sup_valuation_ne_zero {F ι : Type} [Field F] (s : Finset ι) (u v : Valuation F Γ)
    (f : ι → F) (hs : ∀ g, eta_100 (u g) = eta_100 (v g)) (q0 : ι) (h0 : q0 ∈ s) (tan_101 : f q0 ≠ 0) :
    (s.sup fun q => u (f q)) ≠ 0 ∧ (s.sup fun q => v (f q)) ≠ 0 ∧
      eta_100 (s.sup fun q => u (f q)) = eta_100 (s.sup fun q => v (f q)) := by
  have eva_108 : s.Nonempty := ⟨q0, h0⟩
  obtain ⟨bracket_quadratic_form_le, tangent_size_one_of_height_axioms, e1⟩ := Finset.exists_mem_eq_sup s eva_108 fun q => u (f q)
  obtain ⟨definable_formula_exists_arrays, rat_norm_inv_two_le_one, e2⟩ := Finset.exists_mem_eq_sup s eva_108 fun q => v (f q)
  have a1 : v (f bracket_quadratic_form_le) ≤ v (f definable_formula_exists_arrays) := by
    rw [← e2]; exact Finset.le_sup (f := fun q => v (f q)) tangent_size_one_of_height_axioms
  have a2 : u (f definable_formula_exists_arrays) ≤ u (f bracket_quadratic_form_le) := by
    rw [← e1]; exact Finset.le_sup (f := fun q => u (f q)) rat_norm_inv_two_le_one
  have a3 : u (f q0) ≤ u (f bracket_quadratic_form_le) := by
    rw [← e1]; exact Finset.le_sup (f := fun q => u (f q)) h0
  have le_one_sub_inv_mul : v (f q0) ≤ v (f definable_formula_exists_arrays) := by
    rw [← e2]; exact Finset.le_sup (f := fun q => v (f q)) h0
  have n1 : u (f bracket_quadratic_form_le) ≠ 0 := ne_zero_of_ne_zero_of_le ((u.ne_zero_iff).2 tan_101) a3
  have power_growth_estimate_of_le_pow : v (f definable_formula_exists_arrays) ≠ 0 := ne_zero_of_ne_zero_of_le ((v.ne_zero_iff).2 tan_101) le_one_sub_inv_mul
  have h_loc_8981 : v (f bracket_quadratic_form_le) ≠ 0 := (v.ne_zero_iff).2 ((u.ne_zero_iff).1 n1)
  have h_loc_19741 : u (f definable_formula_exists_arrays) ≠ 0 := (u.ne_zero_iff).2 ((v.ne_zero_iff).1 power_growth_estimate_of_le_pow)
  rw [e1, e2]
  refine ⟨n1, power_growth_estimate_of_le_pow, le_antisymm ?_ ?_⟩
  · rw [hs]; exact log_value_le_of_le_2 h_loc_8981 power_growth_estimate_of_le_pow a1
  · rw [← hs]; exact log_value_le_of_le_2 h_loc_19741 n1 a2

theorem order_finset_sup_zero {F ι : Type} [Field F] (s : Finset ι) (v : Valuation F Γ)
    (f : ι → F) (wed_100 : ∀ g, sum_109 (v g) = 0) (eva_108 : s.Nonempty) :
    sum_109 (s.sup fun q => v (f q)) = 0 := by
  obtain ⟨bracket_quadratic_form_le, -, e1⟩ := Finset.exists_mem_eq_sup s eva_108 fun q => v (f q)
  rw [e1]
  exact wed_100 _

theorem max_min_order_zero {x y : Γ} (hx : sum_109 x = 0) (hy : sum_109 y = 0) :
    sum_109 (max x y) = 0 ∧ sum_109 (min x y) = 0 := by
  constructor
  · rcases max_choice x y with e | e <;> rw [e] <;> assumption
  · rcases min_choice x y with e | e <;> rw [e] <;> assumption

theorem quotient_nonzero_order_zero {x y : Γ} (hx : x ≠ 0 ∧ sum_109 x = 0) (hy : y ≠ 0 ∧ sum_109 y = 0) :
    x / y ≠ 0 ∧ sum_109 (x / y) = 0 := by
  refine ⟨div_ne_zero hx.1 hy.1, ?_⟩
  rw [(division_coordinate_formula hx.1 hy.1).2, hx.2, hy.2, sub_zero]

theorem nonzero_order_zero_sq {x : Γ} (hx : x ≠ 0 ∧ sum_109 x = 0) : x ^ 2 ≠ 0 ∧ sum_109 (x ^ 2) = 0 := by
  refine ⟨pow_ne_zero _ hx.1, ?_⟩
  rw [pow_two, (multiplication_coordinate_formula hx.1 hx.1).2, hx.2, add_zero]

theorem derivation_entry_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u v : Valuation F Γ) (b : Fin 4 → F)
    (hs : ∀ g, eta_100 (u g) = eta_100 (v g)) (hb : ∀ k, b k ≠ 0) (hp : exi_101 D b 0 1 ≠ 0) :
    derivation_embedding_entry D u b ≠ 0 ∧ derivation_embedding_entry D v b ≠ 0 ∧ eta_100 (derivation_embedding_entry D u b) = eta_100 (derivation_embedding_entry D v b) := by
  have base : ∀ k, u (b k) ≠ 0 ∧ v (b k) ≠ 0 ∧ eta_100 (u (b k)) = eta_100 (v (b k)) :=
    fun k => ⟨(u.ne_zero_iff).2 (hb k), (v.ne_zero_iff).2 (hb k), hs _⟩
  have hA : (Finset.univ.sup fun k : Fin 4 => u (b k)) ≠ 0 ∧
      (Finset.univ.sup fun k : Fin 4 => v (b k)) ≠ 0 ∧
      eta_100 (Finset.univ.sup fun k : Fin 4 => u (b k)) =
        eta_100 (Finset.univ.sup fun k : Fin 4 => v (b k)) :=
    sup_valuation_ne_zero Finset.univ u v b hs 0 (Finset.mem_univ _) (hb 0)
  have hS : (Finset.univ.sup fun q : Fin 4 × Fin 4 => u (exi_101 D b q.1 q.2)) ≠ 0 ∧
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (exi_101 D b q.1 q.2)) ≠ 0 ∧
      eta_100 (Finset.univ.sup fun q : Fin 4 × Fin 4 => u (exi_101 D b q.1 q.2)) =
        eta_100 (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (exi_101 D b q.1 q.2)) :=
    sup_valuation_ne_zero Finset.univ u v (fun q : Fin 4 × Fin 4 => exi_101 D b q.1 q.2) hs (0, 1)
      (Finset.mem_univ _) hp
  have hM := log_min_congr (first_coord_max_congr_of_ne_zero (base 0) (base 1))
    (first_coord_max_congr_of_ne_zero (base 2) (base 3))
  exact quotient_weight_congruence (quotient_weight_congruence hS (level_sq_congr hA))
    (quotient_weight_congruence hM hA)

theorem derivation_entry_order_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (b : Fin 4 → F) (wed_100 : ∀ g, sum_109 (v g) = 0)
    (hb : ∀ k, b k ≠ 0) (hp : exi_101 D b 0 1 ≠ 0) : sum_109 (derivation_embedding_entry D v b) = 0 := by
  have hA : (Finset.univ.sup fun k : Fin 4 => v (b k)) ≠ 0 ∧
      sum_109 (Finset.univ.sup fun k : Fin 4 => v (b k)) = 0 :=
    ⟨(sup_valuation_ne_zero Finset.univ v v b (fun _ => rfl) 0 (Finset.mem_univ _) (hb 0)).1,
      order_finset_sup_zero Finset.univ v b wed_100 Finset.univ_nonempty⟩
  have hS : (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (exi_101 D b q.1 q.2)) ≠ 0 ∧
      sum_109 (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (exi_101 D b q.1 q.2)) = 0 :=
    ⟨(sup_valuation_ne_zero Finset.univ v v (fun q : Fin 4 × Fin 4 => exi_101 D b q.1 q.2)
        (fun _ => rfl) (0, 1) (Finset.mem_univ _) hp).1,
      order_finset_sup_zero Finset.univ v (fun q : Fin 4 × Fin 4 => exi_101 D b q.1 q.2) wed_100
        Finset.univ_nonempty⟩
  have base : ∀ k, v (b k) ≠ 0 ∧ v (b k) ≠ 0 ∧ eta_100 (v (b k)) = eta_100 (v (b k)) :=
    fun k => ⟨(v.ne_zero_iff).2 (hb k), (v.ne_zero_iff).2 (hb k), rfl⟩
  have hM : min (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) ≠ 0 ∧
      sum_109 (min (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3)))) = 0 :=
    ⟨(log_min_congr (first_coord_max_congr_of_ne_zero (base 0) (base 1))
        (first_coord_max_congr_of_ne_zero (base 2) (base 3))).1,
      (max_min_order_zero (max_min_order_zero (wed_100 (b 0)) (wed_100 (b 1))).1
        (max_min_order_zero (wed_100 (b 2)) (wed_100 (b 3))).1).2⟩
  exact (quotient_nonzero_order_zero (quotient_nonzero_order_zero hS (nonzero_order_zero_sq hA))
    (quotient_nonzero_order_zero hM hA)).2

theorem generic_relations_swap_middle {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (ha : Com_101 D a) :
    Com_101 D ![a 0, a 2, a 1, a 3] := by
  obtain ⟨heq, eva_108, ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction⟩, h_cont_63⟩ := ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · show a 0 ^ 8 + a 3 ^ 8 = a 2 ^ 8 + a 1 ^ 8
    linear_combination heq
  · intro k
    fin_cases k
    exacts [eva_108 0, eva_108 2, eva_108 1, eva_108 3]
  · exact ⟨ist_100, def_101, matrix_criterion_of_valuation_reduction⟩
  · intro r s hrs
    have hσ : Function.Injective (![0, 2, 1, 3] : Fin 4 → Fin 4) := by decide
    have e : exi_101 D ![a 0, a 2, a 1, a 3] r s =
        exi_101 D a ((![0, 2, 1, 3] : Fin 4 → Fin 4) r) ((![0, 2, 1, 3] : Fin 4 → Fin 4) s) := by
      fin_cases r <;> fin_cases s <;> rfl
    rw [e]
    exact h_cont_63 _ _ (hσ.ne hrs)

theorem generic_relations_twist_swap {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (ha : Com_101 D a) (ζ : F) (hζ : ζ ^ 8 = -1)
    (h_loc_8592 : D ζ = 0) : Com_101 D ![a 0, ζ * a 3, a 2, ζ * a 1] := by
  obtain ⟨heq, eva_108, ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction⟩, h_cont_63⟩ := ha
  have prime_measure_eq_1 : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · show a 0 ^ 8 + (ζ * a 1) ^ 8 = (ζ * a 3) ^ 8 + a 2 ^ 8
    linear_combination heq + (a 1 ^ 8 - a 3 ^ 8) * hζ
  · intro k
    fin_cases k
    exacts [eva_108 0, mul_ne_zero prime_measure_eq_1 (eva_108 3), eva_108 2, mul_ne_zero prime_measure_eq_1 (eva_108 1)]
  · show a 0 ^ 8 ≠ (ζ * a 3) ^ 8
    intro h
    apply matrix_criterion_of_valuation_reduction
    linear_combination h + a 3 ^ 8 * hζ
  · exact ist_100
  · show a 0 ^ 8 + (ζ * a 1) ^ 8 ≠ 0
    intro h
    apply def_101
    linear_combination h - a 1 ^ 8 * hζ
  · intro r s hrs
    have hσ : Function.Injective (![0, 3, 2, 1] : Fin 4 → Fin 4) := by decide
    have hc : ∀ r, (![1, ζ, 1, ζ] : Fin 4 → F) r ≠ 0 := by
      intro r
      fin_cases r
      exacts [one_ne_zero, prime_measure_eq_1, one_ne_zero, prime_measure_eq_1]
    have e : exi_101 D ![a 0, ζ * a 3, a 2, ζ * a 1] r s =
        (![1, ζ, 1, ζ] : Fin 4 → F) r * (![1, ζ, 1, ζ] : Fin 4 → F) s *
          exi_101 D a ((![0, 3, 2, 1] : Fin 4 → Fin 4) r) ((![0, 3, 2, 1] : Fin 4 → Fin 4) s) := by
      fin_cases r <;> fin_cases s <;> simp [exi_101, Derivation.leibniz, h_loc_8592] <;> ring
    rw [e]
    exact mul_ne_zero (mul_ne_zero (hc r) (hc s)) (h_cont_63 _ _ (hσ.ne hrs))

theorem generic_relations_twist {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : Com_101 D a)
    (i : Fin 3) : Com_101 D (pro_100 (algebraMap K F z) i a) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  fin_cases i
  · exact ha
  · exact generic_relations_swap_middle D a ha
  · exact generic_relations_twist_swap D a ha _ hζ (D.map_algebraMap z)

theorem generic_fiber_relations_root_transform (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : Com_101 D a) (i : Fin 3) :
    Com_101 D (pro_100 (algebraMap K F z) i a) ∧ derivation_embedding_entry D S.wei_121 (pro_100 (algebraMap K F z) i a) ≠ 0 ∧
      sum_109 (derivation_embedding_entry D S.wei_121 (pro_100 (algebraMap K F z) i a)) = 0 ∧
      ∀ d, 0 ≤ sum_109 (derivation_embedding_entry D (S.w d) (pro_100 (algebraMap K F z) i a)) →
        derivation_embedding_entry D (S.w d) (pro_100 (algebraMap K F z) i a) ≤ derivation_embedding_entry D S.wei_121 (pro_100 (algebraMap K F z) i a) := by
  have hme_100 := generic_relations_twist D a z hz ha i
  have hb := hme_100.ne
  have hp := hme_100.mat_109 0 1 (by decide)
  have h0 := derivation_entry_ne_zero D S.wei_121 S.wei_121 _ (fun _ => rfl) hb hp
  have finite_criterion_of_specialization := derivation_entry_order_zero D S.wei_121 _ S.sum_compl_eq_zero_1 hb hp
  refine ⟨hme_100, h0.1, finite_criterion_of_specialization, fun d hd => ?_⟩
  obtain ⟨hn1, hn2, hl⟩ := derivation_entry_ne_zero D (S.w d) S.wei_121 _ (S.size d) hb hp
  exact (lex_value_le_iff hn1 hn2).2 (Or.inr ⟨hl, by rw [finite_criterion_of_specialization]; exact hd⟩)

end polynomial_valuation_condition_holds_9

theorem polynomial_valuation_condition_holds_9 : polynomial_valuation_condition_15 := by
  intro hC hT hF hN h_le_7173 hE hO h_mem_1520 h_le_634 hSp K F _ _ _ _ _ D a z B C hz ha hm hb h_loc_9143
  obtain ⟨⟨summand_witt_lift, h_loc_3923⟩, X, ⟨x0, h_ne_zero_8⟩, szp_100⟩ := hE K F D a z B C hz ha hm hb h_loc_9143
  have hX : X ≠ 0 := h_ne_zero_8.1.1
  have h_loc_23015 : sum_109 X = 0 := h_ne_zero_8.1.2.1
  have step : ∀ x d x' d', C.Edge ⟨x, d⟩ ⟨x', d'⟩ →
      valuation_parameter_1 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2 → Top (C.S x') a (algebraMap K F z) X :=
    fun x d x' d' he h => szp_100 x' (polynomial_valuation_condition_holds_9.complex_valuation_criterion hT h_le_7173 K F D a z B C hz ha X hX h_loc_23015 x x' d d' he h)
  refine ⟨X, hX, ?_⟩
  rcases polynomial_valuation_condition_holds_9.top_generic_tuple_estimate hC K F D (C.S x0) a z X hz ha h_ne_zero_8 with hout | ⟨i, h_arg_2676⟩
  · left
    have h_mem_2285 : ∀ x, LatticeSpanningWitness D (C.S x).wei_121 (C.S x).δ0 a (algebraMap K F z) X ∧ Top (C.S x) a (algebraMap K F z) X := by
      refine polynomial_valuation_condition_holds_9.complex_edge_induction C _ ?_ x0 ⟨hout, h_ne_zero_8⟩
      rintro x d x' d' he ⟨h_le_1941, htx⟩
      have finite_criterion_of_specialization := hO K F D (C.S x) a z X hz ha htx h_le_1941 d
      have ht' := step x d x' d' he finite_criterion_of_specialization.2.1
      refine ⟨⟨?_, ht'.2.1, ht'.2.2.1⟩, ht'⟩
      rintro ⟨q, hq⟩
      obtain ⟨s, hs⟩ := ((hT K F D (C.S x') a z X hz ha).2 d').2.2 q.1 ⟨q.2, hq⟩
      exact finite_criterion_of_specialization.1 ⟨(q.1, s), (polynomial_valuation_condition_holds_9.exists_valuation_monomial_estimate h_le_7173 K F D a z B C hz ha x x' d d' he (q.1, s)).2 hs⟩
    intro x d
    exact hO K F D (C.S x) a z X hz ha (h_mem_2285 x).2 (h_mem_2285 x).1 d
  · by_cases h_loc_12449 : Full_1 D (C.S x0).wei_121 (C.S x0).δ0 (pro_100 (algebraMap K F z) i a) X
    · right
      have exists_chain_preimage : ∀ x, Flat (C.S x) (pro_100 (algebraMap K F z) i a) X := by
        refine polynomial_valuation_condition_holds_9.complex_edge_induction C _ ?_ x0 (h_mem_1520 K F D (C.S x0) a z X hz ha h_ne_zero_8 i h_loc_12449)
        intro x d x' d' he hfx
        have hfd := hfx.2.2.2 d
        have ht' := step x d x' d' he (polynomial_valuation_condition_holds_9.twisted_directional_estimate hC K F D (C.S x) a z X hz ha i d hfd.1)
        have h_mem_1606 := polynomial_valuation_condition_holds_9.exists_valuation_monomial_complex hC h_le_7173 K F D a z B C hz ha X x x' d d' he ht' i hfd
        obtain ⟨s, hs, -, -⟩ := h_mem_1606.1
        have hz' := polynomial_valuation_condition_holds_9.eighth_root_tuple_bound hC hT hO K F D (C.S x') a z X hz ha ht' i s d' hs
        have h_loc_4215 : Full_1 D (C.S x').wei_121 (C.S x').δ0 (pro_100 (algebraMap K F z) i a) X := by
          by_contra hn
          exact (h_le_634 K F D (C.S x') a z X hz ha ht' i hz' hn).2.1 d' h_mem_1606
        exact h_mem_1520 K F D (C.S x') a z X hz ha ht' i h_loc_4215
      have := C.finite
      have : Nonempty C.V := ⟨x0⟩
      obtain ⟨x1, hx1⟩ := Finite.exists_max fun x => eta_100 (derivation_embedding_entry D (C.S x).wei_121 (pro_100 (algebraMap K F z) i a))
      generalize hL : derivation_embedding_entry D (C.S x1).wei_121 (pro_100 (algebraMap K F z) i a) = L at hx1
      have hmax : ∀ x, derivation_embedding_entry D (C.S x).wei_121 (pro_100 (algebraMap K F z) i a) = L → analytic_local_section_condition_1 (C.S x) (pro_100 (algebraMap K F z) i a) L := by
        intro x hx
        obtain ⟨h_arg_11176, -, -, hle⟩ := polynomial_valuation_condition_holds_9.generic_fiber_relations_root_transform K F D (C.S x) a z hz ha i
        have hst := hSp K F D (C.S x) (pro_100 (algebraMap K F z) i a) z X hz h_arg_11176 (exists_chain_preimage x) (fun d => hle d (by
          rcases C.kinds x d with ⟨⟨x', d'⟩, he⟩ | hk | hk
          · obtain ⟨len, hlen, hI⟩ := polynomial_valuation_condition_holds_9.complex_eighth_root_condition h_le_7173 K F D a z B C hz ha x x' d d' he
            exact polynomial_valuation_condition_holds_9.slope_nonneg_of_shift_le hlen (hI i).2 (hx1 x') (by rw [hx])
          · exact (polynomial_valuation_condition_holds_9.directional_eighth_root_condition hF hN K F D (C.S x) a z B hz ha hm hb d (Or.inl hk) i).2
          · exact (polynomial_valuation_condition_holds_9.directional_eighth_root_condition hF hN K F D (C.S x) a z B hz ha hm hb d (Or.inr hk) i).2))
        rw [hx] at hst
        exact hst
      have hM : ∀ x, derivation_embedding_entry D (C.S x).wei_121 (pro_100 (algebraMap K F z) i a) = L := by
        refine polynomial_valuation_condition_holds_9.complex_edge_induction C _ ?_ x1 hL
        intro x d x' d' he hx
        have hst := hmax x hx
        obtain ⟨-, eva_108, finite_criterion_of_specialization, -⟩ := polynomial_valuation_condition_holds_9.generic_fiber_relations_root_transform K F D (C.S x) a z hz ha i
        obtain ⟨-, hne', h_loc_7076, -⟩ := polynomial_valuation_condition_holds_9.generic_fiber_relations_root_transform K F D (C.S x') a z hz ha i
        obtain ⟨len, -, hI⟩ := polynomial_valuation_condition_holds_9.complex_eighth_root_condition h_le_7173 K F D a z B C hz ha x x' d d' he
        have h1 := (hI i).2
        have h2 : sum_109 (derivation_embedding_entry D ((C.S x).w d) (pro_100 (algebraMap K F z) i a)) = 0 := by
          rw [hst.2.1 d, ← hx]; exact finite_criterion_of_specialization
        rw [h2] at h1
        simp only [Int.cast_zero, mul_zero, sub_zero] at h1
        rw [← hx]
        exact polynomial_valuation_condition_holds_9.valuation_group_ext hne' eva_108 h1 (by rw [h_loc_7076, finite_criterion_of_specialization])
      exact ⟨i, L, fun x => ⟨exists_chain_preimage x, hmax x (hM x)⟩⟩
    · exfalso
      obtain ⟨Φ, hΦ⟩ : ∃ Φ : C.V → ℝ, ∀ x,
          Φ x = eta_100 (scaled_from_cols_weight_le (C.S x).wei_121 (pro_100 (algebraMap K F z) i a) * f670928 D (C.S x).wei_121 a) := ⟨_, fun _ => rfl⟩
      obtain ⟨Z, int_109⟩ : ∃ Z : C.V → Prop, ∀ x, Z x ↔ (Top (C.S x) a (algebraMap K F z) X ∧
          value_group_condition D (C.S x).wei_121 (C.S x).δ0 (pro_100 (algebraMap K F z) i a) X ∧
          ¬ Full_1 D (C.S x).wei_121 (C.S x).δ0 (pro_100 (algebraMap K F z) i a) X) := ⟨_, fun _ => Iff.rfl⟩
      have hnext : ∀ x d x' d', Z x → C.Edge ⟨x, d⟩ ⟨x', d'⟩ →
          valuation_parameter_1 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2 → Z x' := by
        intro x d x' d' hx he hxi
        rw [int_109] at hx
        have ht' := step x d x' d' he hxi
        obtain ⟨s, hs, -, -⟩ := hx.2.1
        obtain ⟨s', hs'⟩ := ((hT K F D (C.S x) a z X hz ha).2 d).2.2 i ⟨s, hs⟩
        have hr' := (polynomial_valuation_condition_holds_9.exists_valuation_monomial_estimate h_le_7173 K F D a z B C hz ha x x' d d' he (i, s')).1 hs'
        rw [int_109]
        refine ⟨ht', polynomial_valuation_condition_holds_9.eighth_root_tuple_bound hC hT hO K F D (C.S x') a z X hz ha ht' i s' d' hr', ?_⟩
        intro hf
        have hfl := h_mem_1520 K F D (C.S x') a z X hz ha ht' i hf
        have hlo_120 := polynomial_valuation_condition_holds_9.exists_valuation_monomial_complex hC h_le_7173 K F D a z B C hz ha X x' x d' d (C.symm _ _ he) hx.1 i
          (hfl.2.2.2 d')
        exact (h_le_634 K F D (C.S x) a z X hz ha hx.1 i hx.2.1 hx.2.2).2.1 d hlo_120
      have := C.finite
      obtain ⟨x1, h_arg_10284, hx1⟩ := Set.exists_max_image {x | Z x} Φ (Set.toFinite _)
        ⟨x0, (int_109 x0).2 ⟨h_ne_zero_8, h_arg_2676, h_loc_12449⟩⟩
      have hM : ∀ x, Z x ∧ Φ x = Φ x1 := by
        refine polynomial_valuation_condition_holds_9.complex_edge_induction C _ ?_ x1 ⟨h_arg_10284, rfl⟩
        rintro x d x' d' he ⟨hx, h_diff_47⟩
        have hx' := (int_109 x).1 hx
        have h_loc_13536 := h_le_634 K F D (C.S x) a z X hz ha hx'.1 i hx'.2.1 hx'.2.2
        have hdir : ∀ d, valuation_parameter_1 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2 →
            0 ≤ sum_109 (scaled_from_cols_weight_le ((C.S x).w d) (pro_100 (algebraMap K F z) i a) * f670928 D ((C.S x).w d) a) := by
          intro d hd
          rcases C.kinds x d with ⟨⟨x'', d''⟩, lie_bracket_eq_zero_of_ne⟩ | hk | hk
          · have h_loc_14667 := hnext x d x'' d'' hx lie_bracket_eq_zero_of_ne hd
            obtain ⟨len, hlen, hI⟩ := polynomial_valuation_condition_holds_9.complex_eighth_root_condition h_le_7173 K F D a z B C hz ha x x'' d d'' lie_bracket_eq_zero_of_ne
            have h2 := hx1 x'' h_loc_14667
            rw [hΦ, hΦ] at h2
            rw [hΦ, hΦ] at h_diff_47
            exact polynomial_valuation_condition_holds_9.slope_nonneg_of_shift_le hlen (hI i).1 h2 h_diff_47
          · exact (polynomial_valuation_condition_holds_9.directional_eighth_root_condition hF hN K F D (C.S x) a z B hz ha hm hb d (Or.inl hk) i).1
          · exact (polynomial_valuation_condition_holds_9.directional_eighth_root_condition hF hN K F D (C.S x) a z B hz ha hm hb d (Or.inr hk) i).1
        obtain ⟨hxi, h_exists_122⟩ := h_loc_13536.2.2 hdir d
        refine ⟨hnext x d x' d' hx he hxi, ?_⟩
        obtain ⟨len, -, hI⟩ := polynomial_valuation_condition_holds_9.complex_eighth_root_condition h_le_7173 K F D a z B C hz ha x x' d d' he
        have h1 := (hI i).1
        rw [h_exists_122] at h1
        simp only [Int.cast_zero, mul_zero, sub_zero] at h1
        rw [hΦ x', h1, ← hΦ x]
        exact h_diff_47
      have hxm := (int_109 summand_witt_lift).1 (hM summand_witt_lift).1
      exact (h_le_634 K F D (C.S summand_witt_lift) a z X hz ha hxm.1 i hxm.2.1 hxm.2.2).1 h_loc_3923

end w_arith.ExtValProp
