#pragma once
#include <variant>

#include "base.hpp"

// The nodes of trees stand in one vector, and a child is the place of a node ahead of its own.
using Place = std::uint32_t;

struct Integer { std::int64_t value; };
struct Truth { bool is_true; };
struct Byte { std::uint8_t value; };
struct Variable { std::uint32_t id; };
struct Negative { Place a; };
struct Not { Place a; };
struct BitNot { Place a; };
struct Abs { Place a; };
struct Add { Place a, b; };
struct Subtract { Place a, b; };
struct Multiply { Place a, b; };
struct Xor { Place a, b; };
struct And { Place a, b; };
struct Or { Place a, b; };
struct ShiftLeft { Place a; std::uint8_t shift; };
struct ShiftRight { Place a; std::uint8_t shift; };
struct Equals { Place a, b; };
struct IsLess { Place a, b; };
struct IfElse { Place condition, a, b; };
struct Let { std::uint32_t id; Place start, body; bool is_mutable; };

using Ast = std::variant<Integer, Truth, Byte, Variable, Negative, Not, BitNot, Abs, Add, Subtract, Multiply, Xor, And, Or,
                         ShiftLeft, ShiftRight, Equals, IsLess, IfElse, Let>;

struct Forest {
    std::vector<Ast> nodes;
    std::vector<Place> roots;
};

template <typename... F>
struct Cases : F... {
    using F::operator()...;
};

u64 evaluate(const std::vector<Ast>& nodes, Place i, u64 values) {
    auto of = [&](Place i) { return evaluate(nodes, i, values); };
    return std::visit(
        Cases{
            [&](const Integer& n) { return u64(n.value); },
            [&](const Truth& n) { return u64(n.is_true); },
            [&](const Byte& n) { return u64(n.value); },
            [&](const Variable& n) { return (values ^ n.id * 0x9e3779b97f4a7c15) & 0xffffffff; },
            [&](const Negative& n) { return -of(n.a); },
            [&](const Not& n) { return u64(of(n.a) == 0); },
            [&](const BitNot& n) { return ~of(n.a); },
            [&](const Abs& n) { u64 x = of(n.a); return std::int64_t(x) < 0 ? -x : x; },
            [&](const Add& n) { return of(n.a) + of(n.b); },
            [&](const Subtract& n) { return of(n.a) - of(n.b); },
            [&](const Multiply& n) { return of(n.a) * (of(n.b) | 1); },
            [&](const Xor& n) { return of(n.a) ^ of(n.b); },
            [&](const And& n) { return of(n.a) & of(n.b); },
            [&](const Or& n) { return of(n.a) | of(n.b); },
            [&](const ShiftLeft& n) { return of(n.a) << n.shift; },
            [&](const ShiftRight& n) { return of(n.a) >> n.shift; },
            [&](const Equals& n) { return u64(of(n.a) == of(n.b)); },
            [&](const IsLess& n) { return u64(std::int64_t(of(n.a)) < std::int64_t(of(n.b))); },
            [&](const IfElse& n) { return of(n.condition) & 1 ? of(n.a) : of(n.b); },
            [&](const Let& n) { return evaluate(nodes, n.body, values ^ (of(n.start) + n.id + (n.is_mutable ? 17 : 3))); },
        },
        nodes[i]);
}

u64 count_constants(const std::vector<Ast>& nodes) {
    u64 sum = 0;
    auto two = [&](auto& n, auto join) {
        auto a = std::get_if<Integer>(&nodes[n.a]), b = std::get_if<Integer>(&nodes[n.b]);
        if (a && b) sum += join(u64(a->value), u64(b->value));
    };
    for (const Ast& node : nodes) {
        if (auto n = std::get_if<Add>(&node)) two(*n, [](u64 x, u64 y) { return x + y ^ 1; });
        else if (auto n = std::get_if<Subtract>(&node)) two(*n, [](u64 x, u64 y) { return x - y ^ 2; });
        else if (auto n = std::get_if<Multiply>(&node)) two(*n, [](u64 x, u64 y) { return x * y ^ 3; });
        else if (auto n = std::get_if<Negative>(&node)) {
            if (auto a = std::get_if<Integer>(&nodes[n->a])) sum += u64(-a->value) ^ 4;
        } else if (auto n = std::get_if<IfElse>(&node)) {
            if (auto c = std::get_if<Truth>(&nodes[n->condition])) sum += c->is_true ? u64(n->a) + 5 : u64(n->b) + 6;
        } else if (auto n = std::get_if<Not>(&node)) {
            if (auto a = std::get_if<Truth>(&nodes[n->a])) sum += a->is_true ? 7 : 8;
        }
    }
    return sum;
}

u64 evaluate_all(const Forest& forest, u64 rounds) {
    u64 sum = start;
    for (u64 r = 0; r < rounds; r++) {
        u64 values = mix(r + 1);
        for (Place root : forest.roots) sum = fold(sum, evaluate(forest.nodes, root, values));
    }
    return fold(sum, count_constants(forest.nodes));
}

Ast leaf(u64 r) {
    switch (r % 4) {
    case 0: return Integer{std::int64_t(r - 1073741824 & 65535) - 32768};
    case 1: return Truth{(r >> 2 & 1) != 0};
    case 2: return Byte{std::uint8_t(r >> 3)};
    default: return Variable{std::uint32_t(r >> 4 & 63)};
    }
}

Ast one(u64 kind, Place a, std::uint8_t shift) {
    switch (kind) {
    case 0: return Negative{a};
    case 1: return Not{a};
    case 2: return BitNot{a};
    case 3: return Abs{a};
    case 4: return ShiftLeft{a, shift};
    default: return ShiftRight{a, shift};
    }
}

Ast two(u64 kind, Place a, Place b) {
    switch (kind) {
    case 0: return Add{a, b};
    case 1: return Subtract{a, b};
    case 2: return Multiply{a, b};
    case 3: return Xor{a, b};
    case 4: return And{a, b};
    case 5: return Or{a, b};
    case 6: return Equals{a, b};
    default: return IsLess{a, b};
    }
}

struct Grower {
    std::vector<Ast> nodes;
    u64 state = 0x123456789abcdef0;

    u64 next() { return (state = following(state)) >> 32; }

    Place grow(u64 size) {
        u64 r = next();
        Ast node;
        if (size == 1) {
            node = leaf(r);
        } else if (size == 2 || (size > 3 && r % 16 < 6)) {
            Place a = grow(size - 1);
            node = one(size == 2 ? r % 6 : r % 16, a, r >> (size == 2 ? 4 : 5) & 7);
        } else if (size == 3 || r % 16 < 14) {
            u64 first = size == 3 ? 1 : 1 + next() % (size - 2);
            Place a = grow(first), b = grow(size - 1 - first);
            node = two(size == 3 ? r % 8 : r % 16 - 6, a, b);
        } else {
            u64 first = 1 + next() % (size - 3), second = 1 + next() % (size - first - 2);
            Place a = grow(first), b = grow(second), c = grow(size - 1 - first - second);
            if (r % 16 == 14) node = IfElse{a, b, c};
            else node = Let{std::uint32_t(r >> 6 & 63), a, b, (r >> 12 & 1) != 0};
        }
        nodes.push_back(node);
        return Place(nodes.size() - 1);
    }
};

Forest make_forest(u64 trees, u64 size) {
    Grower grower;
    std::vector<Place> roots;
    for (u64 i = 0; i < trees; i++) roots.push_back(grower.grow(size));
    return {std::move(grower.nodes), std::move(roots)};
}
