#!/usr/bin/env python3
"""Independent exact computation for even-interior causal intervals & BD actions."""

# Standard Library
from itertools import permutations

# First Party
from ouropen_emit import Emitter


def interval_counts(n: int, adj: list[list[bool]]) -> tuple[int, int, int, int]:
    """Return (N2, N3, N4, N5) = intervalCount lt 0..3 for a strict order."""
    counts = [0, 0, 0, 0]
    for x in range(n):
        for y in range(n):
            if adj[x][y]:
                mid = sum(1 for z in range(n) if adj[x][z] and adj[z][y])
                if mid < 4:
                    counts[mid] += 1
    return counts[0], counts[1], counts[2], counts[3]


def interval_count_k(n: int, adj: list[list[bool]], k: int) -> int:
    """Return N_{k+2}(P) = intervalCount lt k for a strict order."""
    total = 0
    for x in range(n):
        for y in range(n):
            if adj[x][y]:
                mid = sum(1 for z in range(n) if adj[x][z] and adj[z][y])
                if mid == k:
                    total += 1
    return total


def bd_actions(n: int, n2: int, n3: int, n4: int, n5: int) -> tuple[int, int]:
    """Return dimensionless unnormalized (S_BD^(2), S_BD^(4))."""
    s2 = n - 2 * n2 + 4 * n3 - 2 * n4
    s4 = n - n2 + 9 * n3 - 16 * n4 + 8 * n5
    return s2, s4


def layered_order(sizes: tuple[int, ...]) -> list[list[bool]]:
    """Construct a complete layered strict partial order with given layer sizes."""
    layers: list[int] = []
    for idx, sz in enumerate(sizes):
        layers.extend([idx] * sz)
    n = len(layers)
    return [[layers[x] < layers[y] for y in range(n)] for x in range(n)]


def bottleneck_sizes(n: int) -> tuple[int, int, int]:
    """Return (floor((n-2)/2), 2, ceil((n-2)/2))."""
    a = (n - 2) // 2
    return (a, 2, n - 2 - a)


def canonical_form_masks(n: int, out_masks: list[int]) -> tuple[int, ...]:
    """Return the lexicographically minimal adjacency bitmask tuple over S_n."""
    best: tuple[int, ...] | None = None
    for perm in permutations(range(n)):
        inv = [0] * n
        for new_i, old_i in enumerate(perm):
            inv[old_i] = new_i
        rows: list[int] = []
        for new_x in range(n):
            old_x = perm[new_x]
            m = out_masks[old_x]
            rm = 0
            while m:
                lb = m & -m
                old_y = lb.bit_length() - 1
                rm |= 1 << inv[old_y]
                m ^= lb
            rows.append(rm)
        cand = tuple(rows)
        if best is None or cand < best:
            best = cand
    assert best is not None
    return best


def adj_to_masks(n: int, adj: list[list[bool]]) -> list[int]:
    """Convert boolean adjacency matrix to per-vertex outgoing bitmasks."""
    masks = [0] * n
    for x in range(n):
        m = 0
        for y in range(n):
            if adj[x][y]:
                m |= 1 << y
        masks[x] = m
    return masks


def enumerate_labelled_posets(n: int) -> dict[str, int]:
    """Exhaustively enumerate all labelled strict partial orders on n elements."""
    upairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    out = [0] * n
    total = 0
    max_n24 = -1
    max_n4 = -1
    min_s2 = 10**9
    min_s4 = 10**9
    cnt_n24 = 0
    cnt_s2 = 0
    cnt_s4 = 0

    def dfs(idx: int) -> None:
        nonlocal total, max_n24, max_n4, min_s2, min_s4
        nonlocal cnt_n24, cnt_s2, cnt_s4
        if idx == len(upairs):
            for x in range(n):
                ox = out[x]
                m = ox
                while m:
                    lb = m & -m
                    y = lb.bit_length() - 1
                    if out[y] & ~ox:
                        return
                    m ^= lb
            total += 1
            ins = [0] * n
            for x in range(n):
                m = out[x]
                while m:
                    lb = m & -m
                    ins[lb.bit_length() - 1] |= 1 << x
                    m ^= lb
            c0 = c1 = c2 = c3 = 0
            for x in range(n):
                ox = out[x]
                m = ox
                while m:
                    lb = m & -m
                    y = lb.bit_length() - 1
                    k = (ox & ins[y]).bit_count()
                    if k == 0:
                        c0 += 1
                    elif k == 1:
                        c1 += 1
                    elif k == 2:
                        c2 += 1
                    elif k == 3:
                        c3 += 1
                    m ^= lb
            n24 = c0 + c2
            s2, s4 = bd_actions(n, c0, c1, c2, c3)
            if n24 > max_n24:
                max_n24 = n24
                cnt_n24 = 1
            elif n24 == max_n24:
                cnt_n24 += 1
            if c2 > max_n4:
                max_n4 = c2
            if s2 < min_s2:
                min_s2 = s2
                cnt_s2 = 1
            elif s2 == min_s2:
                cnt_s2 += 1
            if s4 < min_s4:
                min_s4 = s4
                cnt_s4 = 1
            elif s4 == min_s4:
                cnt_s4 += 1
            return

        i, j = upairs[idx]
        dfs(idx + 1)
        out[i] |= 1 << j
        dfs(idx + 1)
        out[i] ^= 1 << j
        out[j] |= 1 << i
        dfs(idx + 1)
        out[j] ^= 1 << i

    dfs(0)
    return {
        'total': total,
        'max_n24': max_n24,
        'max_n4': max_n4,
        'min_s2': min_s2,
        'min_s4': min_s4,
        'cnt_n24': cnt_n24,
        'cnt_s2': cnt_s2,
        'cnt_s4': cnt_s4,
    }


def enumerate_naturally_labelled_posets(n: int) -> dict[str, object]:
    """Enumerate all naturally labelled posets on 0..n-1 (covering all isomorphism classes)."""
    rows = [0] * n
    total = 0
    max_n24 = -1
    max_n4 = -1
    min_s2 = 10**9
    min_s4 = 10**9
    ext_n24_raw: list[list[int]] = []
    ext_s2_raw: list[list[int]] = []
    ext_s4_raw: list[list[int]] = []

    def eval_poset() -> None:
        nonlocal total, max_n24, max_n4, min_s2, min_s4
        total += 1
        ins = [0] * n
        for x in range(n):
            m = rows[x]
            while m:
                lb = m & -m
                ins[lb.bit_length() - 1] |= 1 << x
                m ^= lb
        c0 = c1 = c2 = c3 = 0
        for x in range(n):
            ox = rows[x]
            m = ox
            while m:
                lb = m & -m
                y = lb.bit_length() - 1
                k = (ox & ins[y]).bit_count()
                if k == 0:
                    c0 += 1
                elif k == 1:
                    c1 += 1
                elif k == 2:
                    c2 += 1
                elif k == 3:
                    c3 += 1
                m ^= lb
        n24 = c0 + c2
        s2, s4 = bd_actions(n, c0, c1, c2, c3)
        if n24 > max_n24:
            max_n24 = n24
            ext_n24_raw.clear()
            ext_n24_raw.append(rows.copy())
        elif n24 == max_n24:
            ext_n24_raw.append(rows.copy())
        if c2 > max_n4:
            max_n4 = c2
        if s2 < min_s2:
            min_s2 = s2
            ext_s2_raw.clear()
            ext_s2_raw.append(rows.copy())
        elif s2 == min_s2:
            ext_s2_raw.append(rows.copy())
        if s4 < min_s4:
            min_s4 = s4
            ext_s4_raw.clear()
            ext_s4_raw.append(rows.copy())
        elif s4 == min_s4:
            ext_s4_raw.append(rows.copy())

    def dfs(i: int) -> None:
        if i < 0:
            eval_poset()
            return

        def sub(j: int, cur: int) -> None:
            if j == n:
                rows[i] = cur
                dfs(i - 1)
                return
            if cur & (1 << j):
                sub(j + 1, cur)
            else:
                sub(j + 1, cur)
                sub(j + 1, cur | (1 << j) | rows[j])

        sub(i + 1, 0)

    dfs(n - 1)
    iso_n24 = {canonical_form_masks(n, r) for r in ext_n24_raw}
    iso_s2 = {canonical_form_masks(n, r) for r in ext_s2_raw}
    iso_s4 = {canonical_form_masks(n, r) for r in ext_s4_raw}
    return {
        'total': total,
        'max_n24': max_n24,
        'max_n4': max_n4,
        'min_s2': min_s2,
        'min_s4': min_s4,
        'iso_n24': iso_n24,
        'iso_s2': iso_s2,
        'iso_s4': iso_s4,
    }


def main() -> None:
    e = Emitter()

    # 1. Exhaustive labelled posets at n = 3 (19), n = 4 (219), n = 5 (4231)
    r3 = enumerate_labelled_posets(3)
    r4 = enumerate_labelled_posets(4)
    r5 = enumerate_labelled_posets(5)

    e.check(
        'exhaustive_posets_n3',
        (
            r3['total'],
            r3['max_n24'],
            r3['max_n4'],
            r3['min_s2'],
            r3['min_s4'],
            r3['cnt_n24'],
            r3['cnt_s2'],
            r3['cnt_s4'],
        )
        == (19, 2, 0, -1, 1, 12, 6, 6),
    )
    e.check(
        'exhaustive_posets_n4',
        (
            r4['total'],
            r4['max_n24'],
            r4['max_n4'],
            r4['min_s2'],
            r4['min_s4'],
            r4['cnt_n24'],
            r4['cnt_s2'],
            r4['cnt_s4'],
        )
        == (219, 5, 1, -6, -16, 12, 12, 12),
    )
    e.check(
        'exhaustive_posets_n5',
        (
            r5['total'],
            r5['max_n24'],
            r5['max_n4'],
            r5['min_s2'],
            r5['min_s4'],
            r5['cnt_n24'],
            r5['cnt_s2'],
            r5['cnt_s4'],
        )
        == (4231, 8, 2, -11, -33, 60, 60, 60),
    )

    # 2. Exhaustive naturally labelled posets for n = 3..7 with exact isomorphism classes
    nat_expected = {
        3: (7, 2, 0, -1, 1, [(1, 1, 1), (0, 2, 1), (1, 2, 0)], [(0, 2, 1), (1, 2, 0)]),
        4: (40, 5, 1, -6, -16, [(1, 2, 1)], [(1, 2, 1)]),
        5: (357, 8, 2, -11, -33, [(1, 2, 2), (2, 2, 1)], [(1, 2, 2), (2, 2, 1)]),
        6: (4824, 12, 4, -18, -66, [(2, 2, 2), (1, 2, 2, 1)], [(2, 2, 2), (1, 2, 2, 1)]),
        7: (
            96428,
            16,
            6,
            -25,
            -99,
            [(2, 2, 3), (3, 2, 2), (2, 2, 2, 1), (1, 2, 2, 2)],
            [(2, 2, 3), (3, 2, 2), (2, 2, 2, 1), (1, 2, 2, 2)],
        ),
    }
    nat_totals: dict[int, int] = {}
    for n, (exp_tot, exp_n24, exp_n4, exp_s2, exp_s4, prof_n24, prof_act) in nat_expected.items():
        res = enumerate_naturally_labelled_posets(n)
        exp_iso_n24 = {canonical_form_masks(n, adj_to_masks(n, layered_order(p))) for p in prof_n24}
        exp_iso_act = {canonical_form_masks(n, adj_to_masks(n, layered_order(p))) for p in prof_act}
        e.check(
            f'exhaustive_iso_extremizers_n{n}',
            (
                res['total'] == exp_tot
                and res['max_n24'] == exp_n24
                and res['max_n4'] == exp_n4
                and res['min_s2'] == exp_s2
                and res['min_s4'] == exp_s4
                and res['iso_n24'] == exp_iso_n24
                and res['iso_s2'] == exp_iso_act
                and res['iso_s4'] == exp_iso_act
            ),
        )
        nat_totals[n] = int(res['total'])

    # 3. Verify bottleneck (floor((n-2)/2), 2, ceil((n-2)/2)) for n = 3..20
    bottle_ok = True
    bottle_data: dict[int, tuple[int, int, int, int, int]] = {}
    for n in range(3, 21):
        adj = layered_order(bottleneck_sizes(n))
        n2, n3, n4, n5 = interval_counts(n, adj)
        s2, s4 = bd_actions(n, n2, n3, n4, n5)
        q = ((n - 2) * (n - 2)) // 4
        if (
            n3 != 0
            or n5 != 0
            or n2 != 2 * (n - 2)
            or n4 != q
            or n2 + n4 != (n * n) // 4 + n - 3
            or s2 != -2 * q - 3 * n + 8
            or s4 != -16 * q - n + 4
        ):
            bottle_ok = False
        bottle_data[n] = (n2, n4, n2 + n4, s2, s4)
    e.check('bottleneck_exact_n3_to_20', bottle_ok)

    # 4. Verify complete 4-layer family Q_{a,d} for all n = 6..20 and 1 <= a <= n - 5
    four_layer_ok = True
    for n in range(6, 21):
        q = ((n - 2) * (n - 2)) // 4
        for a in range(1, n - 4):
            d = n - 4 - a
            adj = layered_order((a, 2, 2, d))
            n2, n3, n4, n5 = interval_counts(n, adj)
            n6 = interval_count_k(n, adj, 4)
            s2, s4 = bd_actions(n, n2, n3, n4, n5)
            ties = (
                n2 + n4 == (n * n) // 4 + n - 3
                and s2 == -2 * q - 3 * n + 8
                and s4 == -16 * q - n + 4
            )
            if (
                n2 != 2 * (n - 2)
                or n3 != 0
                or n4 != 2 * (n - 4)
                or n5 != 0
                or n6 != a * d
                or n2 + n4 != 4 * n - 12
                or s2 != 24 - 7 * n
                or s4 != 132 - 33 * n
                or ties != (n in (6, 7))
            ):
                four_layer_ok = False
    e.check('four_layer_family_n6_to_20', four_layer_ok)

    n2_8, _, n4_8, _ = interval_counts(8, layered_order((2, 2, 2, 2)))
    s2_8, s4_8 = bd_actions(8, n2_8, 0, n4_8, 0)
    e.check(
        'four_layer_shortfall_n8',
        (n2_8, n4_8, n2_8 + n4_8, s2_8, s4_8) == (12, 8, 20, -32, -132),
    )

    # 5. Verify necessity witnesses (n = 2 chain and n = 3 directed 3-cycle)
    chain2 = [[False, True], [False, False]]
    c2_n2, _, c2_n4, _ = interval_counts(2, chain2)
    e.check('necessity_n2_chain', c2_n2 + c2_n4 == 1 and (2 * 2) // 4 + 2 - 3 == 0)

    cyc3 = [
        [False, True, False],
        [False, False, True],
        [True, False, False],
    ]
    cy_n2, _, cy_n4, _ = interval_counts(3, cyc3)
    e.check('necessity_n3_cycle', cy_n2 + cy_n4 == 3 and (3 * 3) // 4 + 3 - 3 == 2)

    # 6. Verify naive poset-deletion increase on (3, 3, 3) -> (3, 2, 3)
    p333_n2, _, p333_n4, p333_n5 = interval_counts(9, layered_order((3, 3, 3)))
    p323_n2, _, p323_n4, p323_n5 = interval_counts(8, layered_order((3, 2, 3)))
    e.check(
        'naive_poset_deletion_increase',
        (p333_n2, p333_n4, p333_n5) == (18, 0, 9)
        and (p323_n2, p323_n4, p323_n5) == (12, 9, 0)
        and (p323_n2 + p323_n4) > (p333_n2 + p333_n4),
    )

    # 7. Verify self-duality of B_n iff n even (n = 3..20): an order
    # anti-automorphism maps minimal elements onto maximal ones, so the two
    # counts must agree; for even n the reversal x -> n-1-x realizes one.
    dual_ok = True
    for n in range(3, 21):
        adj = layered_order(bottleneck_sizes(n))
        mins = sum(1 for y in range(n) if not any(adj[x][y] for x in range(n)))
        maxs = sum(1 for x in range(n) if not any(adj[x][y] for y in range(n)))
        rev_ok = all(
            adj[n - 1 - x][n - 1 - y] == adj[y][x]
            for x in range(n)
            for y in range(n)
        )
        if (mins == maxs) != (n % 2 == 0) or rev_ok != (n % 2 == 0):
            dual_ok = False
    e.check('bottleneck_self_dual_iff_even_n3_to_20', dual_ok)

    # 8. Base-case arithmetic of the k = 8 graph-equality step: f(8) edges,
    # triangle-free degree-square bound 8 f(8), Cauchy-Schwarz degree sum
    # 2 f(8), and the class-size bound 8^2 - 2 f(8) on sum |C_i|^2, whose
    # only positive 3-part solution summing to 8 is {2, 3, 3} with equality.
    k8 = 8
    f8 = bottle_data[k8][2]
    deg_sq_bound = k8 * f8
    deg_sum = 2 * f8
    k8_sq = k8 * k8
    class_sq_bound = k8_sq - 2 * f8
    parts = sorted(
        tuple(sorted((a, b, k8 - a - b)))
        for a in range(1, k8)
        for b in range(1, k8 - a)
        if a * a + b * b + (k8 - a - b) ** 2 <= class_sq_bound
    )
    e.check(
        'base_case_k8_arithmetic',
        deg_sum * deg_sum > k8 * deg_sq_bound
        and f8 == (k8 * k8) // 4 + k8 - 3
        and set(parts) == {(2, 3, 3)}
        and all(
            a * a + b * b + c * c == class_sq_bound for a, b, c in parts
        ),
    )

    # Emit verified scalars
    e.emit('compared_theorems', 11, note='input_param: compared pure-kernel Lean 4 theorems')
    e.emit('labelled_posets_n3', r3['total'], note='Labelled posets at n = 3')
    e.emit('labelled_posets_n4', r4['total'], note='Labelled posets at n = 4')
    e.emit('labelled_posets_n5', r5['total'], note='Labelled posets at n = 5')
    e.emit(
        'labelled_posets_n3_to_5',
        r3['total'] + r4['total'] + r5['total'],
        note='Total labelled posets exhaustively checked for n = 3..5',
    )
    e.emit('nat_posets_n6', nat_totals[6], note='Naturally labelled posets at n = 6')
    e.emit('nat_posets_n7', nat_totals[7], note='Naturally labelled posets at n = 7')
    e.emit(
        'nat_posets_n3_to_7',
        sum(nat_totals.values()),
        note='Total naturally labelled posets exhaustively checked for n = 3..7',
    )
    e.emit('ext_n24_n3', r3['cnt_n24'], note='Labelled N_2+N_4 maximizers at n = 3')
    e.emit('ext_act_n3', r3['cnt_s2'], note='Labelled BD action minimizers at n = 3')
    e.emit('ext_n4', r4['cnt_n24'], note='Labelled extremizers at n = 4 (unique unlabelled)')
    e.emit('ext_n5', r5['cnt_n24'], note='Labelled extremizers at n = 5 (dual pair)')

    for n in (3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 20):
        n2, n4, n24, s2, s4 = bottle_data[n]
        e.emit(f'bn_n2_n{n}', n2, note=f'Bottleneck N_2 at n = {n}')
        e.emit(f'bn_n4_n{n}', n4, note=f'Bottleneck N_4 at n = {n}')
        e.emit(f'max_even_n{n}', n24, note=f'Exact max N_2 + N_4 at n = {n}')
        e.emit(f'min_bd2_n{n}', s2, note=f'Exact min S_BD^(2) at n = {n}')
        e.emit(f'min_bd4_n{n}', s4, note=f'Exact min S_BD^(4) at n = {n}')
        e.emit(f'turan_k4_n{n}', (n * n) // 3, note=f'K_4-free Turan bound floor(n^2/3) at n = {n}')

    e.emit('base8_deg_sq_bound', deg_sq_bound, note='Triangle-free bound 8 f(8) on sum deg^2 at k = 8')
    e.emit('base8_deg_sum', deg_sum, note='Degree sum 2 f(8) at k = 8')
    e.emit('base8_class_sq_bound', class_sq_bound, note='Bound 8^2 - 2 f(8) on sum |C_i|^2 at k = 8')
    e.emit('poset_del_before', p333_n2 + p333_n4, note='N_2+N_4 on (3,3,3) before vertex deletion')
    e.emit('poset_del_after', p323_n2 + p323_n4, note='N_2+N_4 on (3,2,3) after deleting middle vertex')
    e.emit('bottleneck_checked_max_n', max(bottle_data), note='Maximum n verified for bottleneck exact equality')
    e.save()


if __name__ == '__main__':
    main()
