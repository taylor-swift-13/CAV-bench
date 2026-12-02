/*
Your task is to determine if a person correctly guessed the results of a number of matches.
You are given two arrays of scores and guesses of equal length, where each index shows a match.
Return an array of the same length denoting how far off each guess was. If they have guessed correctly,
the value is 0, and if not, the value is the absolute difference between the guess and the score.
*/

typedef struct {
    int* data;
    int size;
} IntArray;

IntArray *malloc_int_array_struct();
/*@ spec malloc_int_array_struct();
    requires true;
    ensures !is_null(return);
        take D = W<int *>(member_shift<IntArray>(return,data));
        take N = W<int>(member_shift<IntArray>(return,size));
@*/

int *malloc_int_array(int size);
/*@ spec malloc_int_array(integer size);
    requires 0 <= size && size < 2147483647;
    ensures !is_null(return); take U = each (integer k; 0 <= k && k < size) { W<int>(array_shift<int>(return, k)) };
@*/

int abs(int x)
/*@ requires -2147483648 < x; ensures return == (x < 0 ? -x : x); @*/
{
    if (x < 0) return -x;
    else return x;
}

IntArray *p152_compare(int* game, int game_size, int* guess, int guess_size)
/*@ requires 0 <= game_size && game_size < 2147483647; guess_size == game_size;
    take G = each (integer k; 0 <= k && k < game_size) { RW<int>(array_shift<int>(game, k)) };
    take H = each (integer k; 0 <= k && k < game_size) { RW<int>(array_shift<int>(guess, k)) };
    each (integer k; 0 <= k && k < game_size) { -2147483648 < G[k]-H[k] && G[k]-H[k] <= 2147483647 };
    ensures !is_null(return);
    take D = RW<int *>(member_shift<IntArray>(return,data)); !is_null(D);
    take N = RW<int>(member_shift<IntArray>(return,size)); N == game_size;
    take O = each (integer k; 0 <= k && k < game_size) { RW<int>(array_shift<int>(D, k)) };
    each (integer k; 0 <= k && k < game_size) { O[k] == (G[k] >= H[k] ? G[k]-H[k] : H[k]-G[k]) };
    take RG = each (integer k; 0 <= k && k < game_size) { RW<int>(array_shift<int>(game, k)) }; RG == G;
    take RH = each (integer k; 0 <= k && k < game_size) { RW<int>(array_shift<int>(guess, k)) }; RH == H;
@*/
{
    IntArray *out = malloc_int_array_struct();
    int n = game_size < guess_size ? game_size : guess_size;
    out->size = n;
    out->data = malloc_int_array(n);
    int *data = out->data;
    if (data == 0) {
        out->size = 0;
        return out;
    }
    int i;

    for (i=0;i<n;i++)
    /*@ inv {game_size} unchanged;
        {game} unchanged;
        {guess} unchanged;
        {guess_size} unchanged;
        0 <= i && i <= game_size; !is_null(out); !is_null(data); n == game_size; guess_size == game_size;
        take RG = each (integer k; 0 <= k && k < game_size) { RW<int>(array_shift<int>(game, k)) }; RG == G;
    take RH = each (integer k; 0 <= k && k < game_size) { RW<int>(array_shift<int>(guess, k)) }; RH == H;
        take D = RW<int *>(member_shift<IntArray>(out,data)); D == data;
        take N = RW<int>(member_shift<IntArray>(out,size)); N == game_size;
        take P = each (integer k; 0 <= k && k < i) { RW<int>(array_shift<int>(data, k)) };
        take U = each (integer k; i <= k && k < game_size) { W<int>(array_shift<int>(data, k)) };
        each (integer k; 0 <= k && k < i) { P[k] == (G[k] >= H[k] ? G[k]-H[k] : H[k]-G[k]) }; @*/ {
        int diff;
        int value;
        /*@ focus W<int>, i; @*/
        /*@ focus RW<int>, i; @*/
        /*@ instantiate i; @*/
        diff = game[i] - guess[i];
        value = abs(diff);
        data[i] = value;

    }
    return out;
}
